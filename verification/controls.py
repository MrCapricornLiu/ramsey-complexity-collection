"""Exercise the offline log checker on scratch copies of one accepted profile."""
from pathlib import Path
import json
import runpy
import shutil
import tempfile


HERE = Path(__file__).resolve().parent
CHECK = runpy.run_path(str(HERE / "check.py"))
ORIGINAL = HERE / "compiler"


def validate(p):
    return CHECK["proof"](p, *CHECK["sources"](p))


def expect_failure(rel, old, new, reason, refresh=True):
    # Each mutant starts from the accepted input. In most cases update the
    # file hashes too, so that rejection requires looking inside the record.
    with tempfile.TemporaryDirectory() as parent:
        p = Path(parent) / ORIGINAL.name
        shutil.copytree(ORIGINAL, p)
        d = p / "proof"
        f = d / rel
        data = f.read_text()
        if old not in data or old == new:
            raise ValueError("invalid mutation "+rel)
        f.write_text(data.replace(old, new, 1))
        if refresh:
            summary = d / "summary.json"
            report = json.loads(summary.read_text())
            if rel in report["matched"]:
                report["matched"][rel] = CHECK["digest"](f)
                summary.write_text(json.dumps(report, sort_keys=True, indent=2)+"\n")
            lock = d / "verified.sha256"
            names = [r.split("  ", 1)[1] for r in lock.read_text().splitlines()]
            lock.write_text("".join(f"{CHECK['digest'](p/n)}  {n}\n" for n in names))
        try:
            validate(p)
        except ValueError as err:
            if reason not in str(err):
                raise
            print("Rejected", rel, "via", reason)
            return
        raise ValueError("mutation accepted "+rel)


if __name__ == "__main__":
    original = validate(ORIGINAL)
    print("Accepted compiler record", original[2])
    expect_failure("inspection.txt", "Audited", "Missing", "record manifest mismatch", False)
    expect_failure("types.txt", "Ramsey.Unary.CompilationGoal", "True", "type controls")
    expect_failure("axioms.txt", "Quot.sound]", "Quot.sound, sorryAx]", "sorryAx")
    expect_failure("positive.json", '"Quot.sound"', '"Quot.sound", "sorryAx"', "comparator input")
    expect_failure("A-replay.log", "nanoda kernel accepts the solution",
                   "nanoda absent", "A-replay.log kernel results")
    expect_failure("B-replay.log", "Exit 1.", "Exit 0.", "B-replay.log exit codes")
    expect_failure("A-compare.log", "Both builds agree.", "No comparison",
                   "A-compare.log lacks Both builds agree.")
    expect_failure("B-default.log", "Uses axioms: propext,", "Uses axioms: sorryAx,",
                   "B-default.log axiom report")
    expect_failure("B-default.log", "Lean default kernel accepts the solution",
                   "missing", "B-default.log kernel results")
    if validate(ORIGINAL) != original:
        raise ValueError("source changed")
    print("Original rechecked. Nine negative controls passed. No kernel invoked.")
