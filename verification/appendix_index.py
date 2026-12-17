"""Connect short identifiers in the eight appendices to the compiled Lean inventory."""
from pathlib import Path
import argparse
import re

V = Path(__file__).resolve().parent
ROOT = V.parent
PAPERS = {
    "C1": ("sensitivity", "extended"),
    "C2": ("cliqueNext", "compiler", "actual"),
    "C3": ("lists", "totalCost"),
    "C4": ("cellDag", "cellTree", "extended", "prune"),
    "C5": ("charge", "extended"),
    "C5K": ("paletteLift",),
    "C5R": ("multicolourClean",),
    "C6": ("filters", "extended"),
}
NAMESPACES = {"Ramsey", "BinaryRamsey.Branch", "Ramsey.Unary",
              "Ramsey.Transversal", "Ramsey.AdaptiveCode"}
BUILTINS = {"Type", "Classical.choice", "propext", "Quot.sound"}


def require(cond, what):
    if not cond:
        raise ValueError(what)


def qualify(code, name):
    if name.startswith(("Ramsey.", "BinaryRamsey.")):
        return name
    if code == "C1" and name in {"IsInput", "LiteralTree", "Refutation"}:
        return "BinaryRamsey.Branch." + name
    if code == "C2":
        return "Ramsey.Unary." + name
    if code == "C3" and "." not in name:
        return "Ramsey.Transversal." + name
    if code == "C5" and name == "used":
        return "Ramsey.Parity.ProductProof.used"
    if code == "C5R" and name in {"Scale.single_valid", "shieldPlan_valid"}:
        return "Ramsey.Triangular." + name
    if code == "C6":
        return "Ramsey.AdaptiveCode." + name
    return "Ramsey." + name


def read(code):
    part = "exact.tex" if code == "C5R" else "verification.tex"
    path = f"papers/{code}/source/{part}"
    text = (ROOT / path).read_text()
    start = text.index(r"\section{Formal statements and scope}")
    for item in re.finditer(r"\\texttt\{([^}]+)\}", text[start:]):
        name = item[1].replace(r"\_", "_")
        if name in PAPERS[code] or name in NAMESPACES or name in BUILTINS or name.endswith(".lean"):
            continue
        yield name, f"{path}#L{text.count(chr(10),0,start+item.start())+1}"


def declarations(directory):
    table = {}
    for line in (directory / "inventory.tsv").read_text().splitlines():
        if line.startswith("D\t"):
            _, name, module, lo, hi, kind, *_ = line.split("\t")
            require(name not in table, name)
            table[name] = (module, int(lo), int(hi), kind)
    return table


def entries(code, table):
    modules = set()
    pairs, goals = set(), set()
    for key in PAPERS[code]:
        paths = (V / key / "source.sha256").read_text().splitlines()
        modules.update(x.split("  ")[1] for x in paths)
        for row in (V / key / "pairs.tsv").read_text().splitlines():
            theorem, goal = row.split("\t")
            pairs.add(theorem)
            goals.add(goal)
    for short, text in dict_from_first(read(code)).items():
        name = qualify(code, short)
        require(name in table, (code, short, name))
        module, lo, hi, kind = table[name]
        file = module.replace(".", "/") + ".lean"
        require(file in modules, (code, name, module))
        if lo == 0:
            parent = name.rsplit(".",1)[0]
            require(parent in table and table[parent][0] == module, ("missing source range", name))
            _, lo, hi, _ = table[parent]
        require(1 <= lo <= hi <= len((ROOT / "formal" / file).read_text().splitlines()), name)
        role = "paired proof" if name in pairs else "paired goal" if name in goals else kind
        yield f"| [`{short}`](../{text}) | [`{name}`](../formal/{file}#L{lo}-L{hi}) | {role} |"


def dict_from_first(items):
    paths = {}
    for name, path in items:
        paths.setdefault(name, path)
    return paths


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path, help="output directory of combined.py --inspect")
    args = p.parse_args()
    table = declarations(args.directory)
    print("# Appendix names\n")
    print("Each short name links to its first occurrence in the paper's formalization appendix. "
          "The next column gives the full Lean name and a link to the declaration or its enclosing structure. "
          "The last column marks pairs in the paper's profiles and otherwise reports the Lean declaration kind. "
          "The table omits profile names, namespaces, file names, universe notation and standard axioms.\n")
    print(" · ".join(f"[{code}](#{code.lower()})" for code in PAPERS))
    for code in PAPERS:
        print(f"\n## {code}\n")
        print("| In the paper | Lean declaration | Role |")
        print("| --- | --- | --- |")
        for item in entries(code, table):
            print(item)


if __name__ == "__main__":
    main()
