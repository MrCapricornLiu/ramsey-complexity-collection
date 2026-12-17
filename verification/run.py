"""Run the pinned toolchain in a specified fresh staging directory."""
from pathlib import Path
import os
import sys

formal = Path(sys.argv[1]).resolve()
if not ((formal / "source.sha256").is_file() and (formal / "Ramsey.lean").is_file()):
    raise SystemExit("missing stage")
os.chdir(formal)
os.execvp("lake", ["lake", *sys.argv[2:]])
