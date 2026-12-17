"""Recheck the compact Lean records against local sources. Does not run any kernel."""
from hashlib import sha256
from pathlib import Path
import argparse
import json
import re
import runpy


V = Path(__file__).resolve().parent
STAGE = runpy.run_path(str(V / "stage.py"))
PROFILES = ("extended sensitivity cliqueNext compiler actual lists totalCost "
            "cellTree cellDag prune charge multicolourClean paletteLift filters").split()
KERNELS = ["Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron", "Lean default"]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
BASE = ["pairs.tsv", "source.sha256", "Ramsey.lean", "Negative.lean", "inspect.txt"]


def require(cond, why):
    if not cond:
        raise ValueError(why)


def digest(p):
    return sha256(p.read_bytes()).hexdigest()


def contains(p, *items):
    lines = p.read_text().splitlines()
    for x in items:
        require(x in lines, f"{p.name} lacks {x}")
    return lines


def replay_log(path, kernels, codes, *items):
    rows = contains(path, *items)
    ok = [x for x in rows if x.endswith(" kernel accepts the solution")]
    require(ok == [k+" kernel accepts the solution" for k in kernels],
            f"{path.name} kernel results")
    status = [r.split(".")[0] for r in rows if r.startswith("Exit ")]
    require(status == [f"Exit {x}" for x in codes], f"{path.name} exit codes")
    used = [x for x in rows if x.startswith("Uses axioms:")]
    expected = [] if path.name == "A-compare.log" else ["Uses axioms: propext, Quot.sound, Classical.choice"]
    require(used == expected, f"{path.name} axiom report")
    require(rows[-1] == items[-1], f"{path.name} incomplete log")


def sources(p):
    src, manifest = STAGE["inputs"](p)
    require((p / "source.sha256").read_text() == manifest, "source mismatch")
    pairs = [line.split("\t") for line in (p / "pairs.tsv").read_text().splitlines()]
    require(pairs and all(len(row)==2 for row in pairs), "pair syntax")
    names = [x[0] for x in pairs]
    check = names + [x for x in (p / "inspect.txt").read_text().splitlines() if x not in names]
    require(len(check)==len(set(check)), "repeated name in profile")
    return {k:v for k,v in src.items() if k.startswith("Ramsey/")}, pairs, check


def proof(p, modules, pairs, names):
    d = p / "proof"
    files = sorted(x for x in d.iterdir() if x.name != "verified.sha256")
    files += sorted(p / f for f in BASE)
    require((d / "verified.sha256").read_text() == "".join(
        f"{digest(f)}  {f.relative_to(p)}\n" for f in files), "record manifest mismatch")
    report = json.loads((d / "summary.json").read_text())
    n = len(pairs)
    require((report["profile"], report["target_count"], report["kernels"]) ==
            (p.name, n, KERNELS), "summary")
    matched = report["matched"]
    require(matched["formal/source.sha256"] == digest(p / "source.sha256"), "source lock")
    require(matched["pairs.tsv"] == digest(p / "pairs.tsv"), "pair lock")
    for f in ("Audit.lean types.txt inspection.txt axioms.txt positive.json negative.json "
              "export-check.txt").split():
        require(matched[f] == digest(d / f), f)
    require(len(matched)==12, "two-build comparison")
    t = (d / "types.txt").read_text().splitlines()
    require([line.split("\t")[:2] for line in t[:-2]]==pairs and t[-2:]==[
        f"Checked {n} theorem types against named closed propositions.",
        f"Rejected {n} added premises and {n} changed targets."], "type controls")
    for line in t[:-2]:
        _,_,proofmod,goalmod = line.split("\t")
        require(proofmod != goalmod and all(m.replace(".","/")+".lean" in modules
                for m in (proofmod,goalmod)), f"modules: {line}")
    require((d / "Audit.lean").read_text() ==
            "import Ramsey\n" + "".join(f"#print axioms {x}\n" for x in names), "audit input")
    ax = (d / "axioms.txt").read_text().splitlines()
    require(len(ax) == len(names), "axiom count")
    for name, line in zip(names,ax):
        if line == f"'{name}' does not depend on any axioms":
            continue
        prefix = f"'{name}' depends on axioms: ["
        require(line.startswith(prefix) and line.endswith("]") and
                set(line[len(prefix):-1].split(", ")) <= set(AXIOMS), line)
    target = [x[0] for x in pairs]
    for f, module, seq in [("positive", "Ramsey", target), ("negative", "Negative", target[:1])]:
        require(json.loads((d / (f+".json")).read_text()) == dict(
            challenge_module="Ramsey", solution_module=module,
            theorem_names=seq, permitted_axioms=AXIOMS), "comparator input")
    inspection = contains(d / "inspection.txt",
        f"Exact type checks passed for {n} theorem-goal pairs.",
        f"Raw signatures, axiom prints and typed inventory agree on {len(names)} names.")
    m = re.fullmatch(r"Audited (\d+) local modules, (\d+) distinct declarations, (\d+) module entries\.",
                     inspection[1])
    require(m and int(m[1]) == len(modules)+1, "module count including import root")
    count = int(m[2])
    export = contains(d / "export-check.txt",
        f"Present: all {count} requested, {count} local names of {count}.",
        "No partial or unsafe definition in the export.",
        f"Axioms: {sorted(AXIOMS)}",
        "Rejected dropped theorem, different kind and added axiom.")
    require(export[0].split()[0] == matched["complete.ndjson"], "export")
    deps = json.loads((STAGE["SOURCE"] / "lake-manifest.json").read_text())["packages"]
    require(len(deps) == 9, "dependency count")
    for b in ("A","B"):
        run = contains(d / f"{b}-build.txt", "No previous local .lake/build True",
                       *(item["name"]+" "+item["rev"] for item in deps),
                       "Rejected the incorrect statement as expected.",
                       "\tExit status: 0",
                       "Build completed with sources unchanged.")
        require(any(x.startswith("Lean (version 4.35.0,") and
                    "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" in x for x in run), "Lean version")
        contains(d / f"{b}-control.txt", "is not definitionally equal to the right-hand side")
        require(report["resumed"][b] ==
                ("Resuming an interrupted build on the same isolated files." in run), "resumption")
        contains(d / f"{b}-inspect.log", *inspection,
                 *(f"{matched[f]}  <{b}>/{f}" for f in
                   ("types.txt", "inventory.tsv", "axioms.txt", "signatures.jsonl")))
        replay_log(d / f"{b}-replay.log", KERNELS, (0,0,1,0), *export,
                 f"{matched['complete.ndjson']}  <{b}>/complete.ndjson",
                 f"{report['negative_control'][b]}  <{b}>/negative.ndjson",
                 f"error: Challenge and solution theorem statement do not match: '{target[0]}'",
                 "The comparator rejected the extra hypothesis.",
                 "Completed all without modifying the sources.")
    replay_log(d / "A-compare.log", KERNELS, (0,), "Your solution is okay!",
               *(f"{h}  <A>/{f}" for f,h in matched.items()), "Both builds agree.")
    b = report["default"]
    require(b in ("A","B"), "default identity")
    replay_log(d / f"{b}-default.log", KERNELS[-1:], (0,),
               "Completed default without modifying the sources.")
    return count, matched["complete.ndjson"], digest(d / "verified.sha256")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profiles", nargs="*", help="default: all 14 accepted configurations")
    parser.add_argument("--sources-only", action="store_true", help="skip all acceptance records")
    parser.add_argument("--deps", action="store_true", help="also check local package commits")
    args = parser.parse_args()
    if args.deps:
        STAGE["verify_packages"]()
    targets, checked, shared = {}, set(), {}
    total = 0
    print("profile\tmodules\tpairs\taudited_names\tdeclarations\texport_sha256\trecord_sha256")
    profiles = args.profiles or PROFILES
    require(len(profiles)==len(set(profiles)), "duplicate profile")
    for key in profiles:
        require(key in PROFILES, key)
        p = V / key
        modules, pairs, names = sources(p)
        for f, data in modules.items():
            require(shared.setdefault(f, data)==data, f"source variant: {f}")
        for t, g in pairs:
            require(targets.setdefault(t,g)==g, "target disagreement: "+t)
        total += len(pairs)
        checked.update(names)
        stats = ("-", "-", "-") if args.sources_only else proof(p, modules, pairs, names)
        print(key, len(modules)+1, len(pairs), len(names), *stats, sep="\t")
    label = "SOURCE CHECK ONLY" if args.sources_only else "ARCHIVED LOG CHECK"
    print(f"# {label} | {len(profiles)} profiles | {total} pairs | {len(targets)} distinct pairs"
          f" | {len(checked)} distinct inspected names | {len(shared)} distinct shared modules")


if __name__ == "__main__":
    main()
