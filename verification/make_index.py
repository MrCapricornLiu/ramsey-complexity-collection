"""Print the theorem index for a fresh combined inspection directory."""
import argparse
from pathlib import Path
import runpy

V = Path(__file__).resolve().parent
CHECK = runpy.run_path(str(V / "check.py"))
require = CHECK["require"]
GROUPS = [
    ("C1", "Changing binary vertex names", ["sensitivity"]),
    ("C2", "Ordered and list-restricted positions", ["cliqueNext", "compiler", "actual"]),
    ("C3", "Transversals and minimum subformulas", ["lists", "totalCost"]),
    ("C4", "Shared proofs, trees and local degree", ["cellDag", "cellTree", "prune"]),
    ("C5", "Strict inputs and detection", ["charge"]),
    ("C5K", "Many colors and fixed clique sizes", ["paletteLift"]),
    ("C5R", "A uniform multicolor bound", ["multicolourClean"]),
    ("C6", "Graph-dependent encodings", ["filters"]),
    ("Shared", "Further binary Ramsey results", ["extended"]),
]


def index(directory):
    decl = {}
    for line in (directory / "inventory.tsv").read_text().splitlines():
        if line.startswith("D\t"):
            _, name, module, lo, hi, kind, *_ = line.split("\t")
            require(name not in decl, name)
            decl[name] = (kind, module, int(lo), int(hi))
    rows = (directory / "types.txt").read_text().splitlines()
    records = {tuple(r.split("\t")[:2]): r for r in rows[:-2]}
    require(len(records) == len(rows) - 2 == 285, "incomplete combined inspection")

    def link(name, kind, module):
        typ, owner, lo, hi = decl[name]
        f = "formal/" + owner.replace(".", "/") + ".lean"
        size = len((V.parent / f).read_text().splitlines())
        require(typ == kind and owner == module and 1 <= lo <= hi <= size, name)
        return f"[`{name}`](../{f}#L{lo}-L{hi})"

    lines = ["# Theorem index", "",
             "Open a proposition to read the exact assumptions, then follow its proof in the adjacent column. "
             "The [scope guide](../VERIFICATION.md) maps these profiles to the eight papers. "
             "The 286 rows contain 285 distinct pairs. The shared profile repeats one C1 pair.", "",
             " · ".join(f"[{code}](#{code.lower()})" for code, _, _ in GROUPS), ""]
    used, total, listed = set(), 0, []
    for code, topic, profiles in GROUPS:
        lines.extend(["## " + code, "", topic, ""])
        for p in profiles:
            listed.append(p)
            lines.extend([f"### {p}", "", f"[Pairs]({p}/pairs.tsv) · [Recorded checks]({p}/proof/)", "",
                          "| Proposition | Proof |", "| --- | --- |"])
            for row in (V / p / "proof/types.txt").read_text().splitlines()[:-2]:
                proof, goal, pm, gm = row.split("\t")
                require(records[(proof, goal)] == row, row)
                used.add((proof, goal))
                total += 1
                lines.append(f"| {link(goal, 'def', gm)} | {link(proof, 'thm', pm)} |")
            lines.append("")
    require(sorted(listed) == sorted(CHECK["PROFILES"]), "profile set")
    require(used == records.keys() and total == 286, "pair count")
    return "\n".join(lines)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="output directory from combined.py --inspect")
    args = parser.parse_args()
    print(index(args.directory), end="")
