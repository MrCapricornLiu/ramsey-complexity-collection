"""Prepare the proof goals, negative control, and inspection inputs, then check the outputs."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re

V = Path(__file__).resolve().parent
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
NAMES = re.compile(r"[\w'.]+")


def require(ok, text):
    if not ok:
        raise ValueError(text)


def create(path, text):
    if path.exists():
        require(text == path.read_text(), f"changed control {path}")
    else:
        with path.open("x") as f:
            f.write(text)


def inputs(d, profile):
    p = V / profile
    require((d / "formal/source.sha256").read_bytes() == (p / "source.sha256").read_bytes(),
            "source list")
    pairs = (p / "pairs.tsv").read_text()
    create(d / "pairs.tsv", pairs)
    names = [s.split("\t")[0] for s in pairs.splitlines()]
    require(names and len(set(names)) == len(names), "pairs")
    extra = (p / "inspect.txt")
    targets = names.copy()
    if extra.is_file():
        targets.extend(q for q in extra.read_text().splitlines() if q not in names)
    require(all(NAMES.fullmatch(q) for q in targets), "syntax")
    require(len(set(targets)) == len(targets), "duplicate audit names")
    create(d / "Audit.lean", "import Ramsey\n" + "".join("#print axioms " + x + "\n" for x in targets))
    for name, module, selected in [("positive", "Ramsey", names), ("negative", "Negative", names[:1])]:
        config = dict(challenge_module="Ramsey", solution_module=module,
                      theorem_names=selected, permitted_axioms=AXIOMS)
        create(d / (name+".json"), json.dumps(config, indent=2)+"\n")
    return names, targets


def inspect(d, names, targets):
    pairs = (d/"pairs.tsv").read_text().splitlines()
    types = (d/"types.txt").read_text().splitlines()
    require(len(types) == len(pairs)+2, "number checked")
    require(["\t".join(x.split("\t")[:2]) for x in types[:-2]] == pairs, "different target")
    require(types[-2:] == [
        f"Checked {len(names)} theorem types against named closed propositions.",
        f"Rejected {len(names)} added premises and {len(names)} changed targets."], "type controls")
    print(f"Exact type checks passed for {len(names)} theorem-goal pairs.")
    rows = [s.split("\t") for s in (d/"inventory.tsv").read_text().splitlines()]
    ms, decls, sigs, mult = set(), {}, set(), Counter()
    kinds = Counter()
    uses = {}
    for row in rows:
        if row[0] == "M":
            _, n, size, contents = row
            require(n not in ms, n)
            ms.add(n)
            cnames = contents.split(",") if contents != "-" else []
            require(int(size) == len(cnames), n)
            mult.update(cnames)
        elif row[0] == "D":
            _, n, m, lo, hi, kind, unsafe, axioms, deps = row
            require(m in ms and n not in decls, n)
            require(unsafe == "false" and kind in {"def","thm","ind","ctor","rec","opaque"}, n)
            require(axioms == "-" or set(axioms.split(",")) <= set(AXIOMS), (n, axioms))
            decls[n] = (kind, m, int(lo), int(hi))
            kinds[kind] += 1
            uses[n] = set() if deps == "-" else set(deps.split(","))
        elif row[0] == "T":
            require(len(row) == 3 and row[1] not in sigs, row[:2])
            sigs.add(row[1])
        else:
            raise ValueError(row[:2])
    expected = {s.split("  ")[1][:-5].replace("/", ".")
                for s in (d/"formal/source.sha256").read_text().splitlines()
                if s.endswith(".lean") and "  Ramsey" in s}
    require(ms == expected, ("missing or extra modules", ms ^ expected))
    require(set(mult) == set(decls), "missing or extra declaration")
    require(sigs == set(targets), ("signatures", sigs ^ set(targets)))
    require(all(decls[n][0] == "thm" for n in names), "theorem kind")
    for row in types[:-2]:
        n, goal, proofmod, targetmod = row.split("\t")
        for label, kind, owner in [(n,"thm",proofmod),(goal,"def",targetmod)]:
            k, m, lo, hi = decls[label]
            require(k == kind and m == owner and 1 <= lo <= hi, ("owner",label))
    audit = (d/"axioms.txt").read_text().splitlines()
    require(len(audit) == len(targets), ("axiom output",len(audit)))
    for n, s in zip(targets, audit):
        if s == f"'{n}' does not depend on any axioms":
            continue
        prefix = f"'{n}' depends on axioms: ["
        require(s.startswith(prefix) and s.endswith("]") and
                set(s[len(prefix):-1].split(", ")) <= set(AXIOMS), s)
    jsonl = [json.loads(r) for r in (d/"signatures.jsonl").read_text().splitlines()]
    require(targets == [r[0] for r in jsonl], "raw signatures")
    require("unexpected-" not in (d/"signatures.jsonl").read_text(), "open types")
    cone = set(names)
    work = names.copy()
    while work:
        more = uses[work.pop()] - cone
        work.extend(more)
        cone.update(more)
    print(f"Audited {len(ms)} local modules, {len(decls)} distinct declarations, "
          f"{sum(mult.values())} module entries.")
    print(f"Closed named targets use {len(cone)} local names via expression dependencies.")
    print(f"Raw signatures, axiom prints and typed inventory agree on {len(targets)} names.")
    print("Allowed axioms", sorted(AXIOMS))
    print("No unsafe or partial definitions. Local declaration kinds", sorted(kinds.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("profile")
    parser.add_argument("run", type=Path)
    parser.add_argument("--inspect", action="store_true")
    args = parser.parse_args()
    data = inputs(args.run, args.profile)
    if args.inspect:
        inspect(args.run, *data)
