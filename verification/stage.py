"""Stage exactly the transitive local imports of a verification profile.

Run from the project root. Staging never overwrites an existing directory.
No local object code is copied. Only the pinned external Lake packages are
reused when --packages is set. There is no dependency update command here.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = ROOT / "formal"
IMPORTS = re.compile(r"^(?:public )?import (Ramsey\.[\w.]+|Mathlib)\s*$", re.M)
LOCKS = ["lean-toolchain", "lake-manifest.json", "lakefile.toml"]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def inputs(profile):
    src = {"Ramsey.lean": (profile / "Ramsey.lean").read_bytes(),
           "Negative.lean": (profile / "Negative.lean").read_bytes()}
    queue = list(src)
    while queue:
        name = queue.pop()
        s = src[name].decode()
        imports = IMPORTS.findall(s)
        for line in s.splitlines():
            if re.match(r"^(?:public )?import ", line):
                require(IMPORTS.fullmatch(line), f"unexpected import in {name} {line!r}")
        for module in imports:
            if module != "Mathlib":
                target = module.replace(".", "/") + ".lean"
                if target not in src:
                    src[target] = (SOURCE / target).read_bytes()
                    queue.append(target)
    for f in LOCKS:
        src[f] = (SOURCE / f).read_bytes()
    manifest = "".join(f"{digest(data)}  {f}\n" for f, data in sorted(src.items()))
    return src, manifest


def verify_packages():
    packages = SOURCE / ".lake" / "packages"
    lock = json.loads((SOURCE / "lake-manifest.json").read_text())["packages"]
    require(len(lock) == 9, "unexpected dependency set")
    for p in lock:
        where = packages / p["name"]
        def git(*args):
            return subprocess.check_output(["git", "--no-replace-objects", "-C", where, *args],
                                           text=True).strip()
        require(git("rev-parse", "HEAD") == p["rev"], p["name"])
        require(not git("status", "--porcelain", "--untracked-files=no"), f"dirty {p['name']}")
        print(p["name"], p["rev"])
    return packages


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile")
    parser.add_argument("--stage", type=Path)
    parser.add_argument("--packages", action="store_true", help="link the pinned package cache")
    args = parser.parse_args()
    require(re.fullmatch(r"[a-zA-Z][a-zA-Z0-9_-]*", args.profile), "profile name")
    profile = HERE / args.profile
    src, manifest = inputs(profile)
    lock = profile / "source.sha256"
    require(lock.read_text() == manifest, "source manifest mismatch")
    print(args.profile, "inputs", len(src), "source.sha256", digest(manifest.encode()))
    if args.stage:
        out = args.stage.resolve()
        require(not out.exists(), "staging path exists")
        cache = verify_packages() if args.packages else None
        out.mkdir(parents=True)
        for f, data in src.items():
            p = out / f
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(data)
        (out / "source.sha256").write_text(manifest)
        if cache:
            (out / ".lake").mkdir()
            (out / ".lake" / "packages").symlink_to(cache, target_is_directory=True)
        print("staged", out)
        print("No previous local .lake/build", not (out / ".lake" / "build").exists())
        require(not (out / ".lake" / "build").exists(), "old local inputs")


if __name__ == "__main__":
    main()
