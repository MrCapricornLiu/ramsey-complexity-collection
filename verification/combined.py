"""Check the combined import root. Use --inspect DIR after building formal/Ramsey.lean."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re
import runpy
import subprocess
import sys


HERE = Path(__file__).resolve().parent
CHECK = runpy.run_path(str(HERE / "check.py"))
AUDIT = runpy.run_path(str(HERE / "audit.py"))
STAGE = CHECK["STAGE"]
SOURCE = STAGE["SOURCE"]
LOCK = HERE / "combined.sha256"
require = CHECK["require"]


def joint_inputs():
    files, owners, goals, names, imports = {}, {}, {}, {}, {}
    for key in CHECK["PROFILES"]:
        profile = HERE / key
        modules, pairs, targets = CHECK["sources"](profile)
        CHECK["proof"](profile, modules, pairs, targets)
        lines = (profile / "Ramsey.lean").read_text().strip().splitlines()
        require(lines[0] == "module", "profile root")
        for line in lines[1:]:
            require(re.fullmatch(r"public import Ramsey\.[\w.]+", line), line)
            imports[line] = None
        for f, data in modules.items():
            require(files.setdefault(f, data) == data, "different bytes for " + f)
        entries = (profile / "proof/types.txt").read_text().splitlines()[:-2]
        for (name, goal), row in zip(pairs, entries, strict=True):
            require(owners.setdefault(name, row) == row, name)
            require(goals.setdefault(goal, name) == name, goal)
        for name in targets:
            names[name] = None
    files["Ramsey.lean"] = ("module\n" + "\n".join(imports) + "\n").encode()
    for f in STAGE["LOCKS"]:
        files[f] = (SOURCE / f).read_bytes()
    manifest = "".join(f"{sha256(v).hexdigest()}  {k}\n" for k,v in sorted(files.items()))
    require(manifest == LOCK.read_text(), "joint inputs differ from the manifest")
    require((SOURCE / "Ramsey.lean").read_bytes() == files["Ramsey.lean"], "combined root")
    require(len(owners) == len(goals) == 285 and len(names) == 1858, "unexpected union")
    require(len(files) == 1271 and len(imports) == 77, "unexpected import closure")
    for path, data in files.items():
        require(data == (SOURCE / path).read_bytes(), path)
    print(f"Matched {len(imports)} direct imports, {len(files)} source files, "
          f"{len(owners)} pairs and {len(names)} inspected names.", flush=True)
    return owners, list(names)


def lake(*args, **kwargs):
    return subprocess.run(["lake", *args], cwd=SOURCE, check=kwargs.pop("check", True), **kwargs)


def inspect(d, owners, names):
    d.mkdir(parents=True)
    (d / "formal").mkdir()
    (d / "formal/source.sha256").write_bytes(LOCK.read_bytes())
    (d / "pairs.tsv").write_text("".join("\t".join(x.split("\t")[:2]) + "\n" for x in owners.values()))
    (d / "Audit.lean").write_text("import Ramsey\n" + "".join("#print axioms " + x + "\n" for x in names))
    for src, result in [(HERE / "Types.lean", "types.txt"), (d / "Audit.lean", "axioms.txt"),
                        (HERE / "Inventory.lean", "inventory.tsv"), (HERE / "Signatures.lean", "signatures.jsonl")]:
        print("Inspecting", src.name, flush=True)
        text = src.read_text()
        for file in ("pairs.tsv", "Audit.lean"):
            text = text.replace(f'"../{file}"', json.dumps(str(d / file), ensure_ascii=False))
        with (d / result).open("xb") as out:
            lake("env", "lean", "-DwarningAsError=true", "--stdin", input=text.encode(), stdout=out)
    AUDIT["inspect"](d, list(owners), names)
    require((d / "types.txt").read_text().splitlines()[:-2] == list(owners.values()),
            "combined proof or target owners differ from the separate profiles")
    print("The combined declaration owners match the profile records.", flush=True)


def replay(d):
    local = [s.split("\t")[1] for s in (d / "inventory.tsv").read_text().splitlines()
             if s.startswith("D\t")]
    output = d / "complete.ndjson"
    extra = ("propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd "
             "Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight "
             "String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam "
             "semiOutParam outParam").split()
    print("Exporting", len(local), "local declarations with dependencies.", flush=True)
    with output.open("xb") as out:
        lake("env", "leanexport", "Ramsey", "--", "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
             *local, *extra, stdout=out)
    audit = subprocess.check_output([sys.executable, "-IBS", HERE / "exports.py",
                                     output, d / "inventory.tsv"])
    (d / "export-check.txt").write_bytes(audit)
    print(audit.decode(), end="", flush=True)
    reports = []
    cmd = ["lake", "check", "--from-export", output, "--paranoid"]
    with (d / "kernels.log").open("x") as log, subprocess.Popen(
        cmd, cwd=SOURCE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
    ) as child:
        for line in child.stdout:
            log.write(line)
            log.flush()
            print(line, end="", flush=True)
            if line.rstrip().endswith(" kernel accepts the solution"):
                reports.append(line.rstrip())
        status = child.wait()
        if status:
            raise subprocess.CalledProcessError(status, cmd)
    require(reports == [x + " kernel accepts the solution" for x in CHECK["KERNELS"]], "kernel reports")


def report(d):
    kernels = (d / "kernels.log").read_text().splitlines()
    accepted = [s for s in kernels if s.endswith(" kernel accepts the solution")]
    require(accepted == [k + " kernel accepts the solution" for k in CHECK["KERNELS"]], "kernel results")
    axioms = [s for s in kernels if s.startswith("Uses axioms:")]
    require(axioms == ["Uses axioms: propext, Quot.sound, Classical.choice"], "kernel axioms")
    files = ["formal/source.sha256", "pairs.tsv", "types.txt", "Audit.lean", "axioms.txt",
             "inventory.tsv", "signatures.jsonl", "export-check.txt"]
    rows = ["Combined Lean replay", "", "SHA-256 of the inspection files", ""]
    for item in files:
        rows.append(f"{sha256((d / item).read_bytes()).hexdigest()}  {item}")
    inventory = (d / "inventory.tsv").read_text().splitlines()
    modules = sum(s.startswith("M\t") for s in inventory)
    n = len((d / "axioms.txt").read_text().splitlines())
    rows.extend(["", *(d / "types.txt").read_text().splitlines()[-2:],
                 f"Inspected {n} named declarations across a development of {modules} modules.",
                 "", "Explicit export in complete.ndjson", "",
                 *(d / "export-check.txt").read_text().splitlines(), "",
                 "lake check --from-export complete.ndjson --paranoid", "", *accepted, *axioms])
    with (d / "report.txt").open("x") as f:
        f.write("\n".join(rows)+"\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inspect", type=Path, help="write fresh inspection outputs here")
    parser.add_argument("--replay", action="store_true", help="also export and replay all local declarations")
    args = parser.parse_args()
    if args.replay and not args.inspect:
        parser.error("--replay requires --inspect DIR")
    data = joint_inputs()
    if args.inspect:
        dest = args.inspect.resolve()
        STAGE["verify_packages"]()
        inspect(dest, *data)
        if args.replay:
            replay(dest)
        require(joint_inputs() == data, "input change")
        if args.replay:
            report(dest)
        print("Combined checks passed.")
