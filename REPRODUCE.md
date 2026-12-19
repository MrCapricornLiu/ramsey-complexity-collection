# Reproducing the collection

Start in the repository root. Choose the checks that match your question. Reading the [scope guide](VERIFICATION.md) and checking the archived records require no Lean installation.

## Overleaf

For a project imported from this repository, set [overleaf.tex](overleaf.tex) in the root as the [main document](https://docs.overleaf.com/getting-started/recompiling-your-project/the-main-document) and choose pdfLaTeX. Edit this line in `overleaf.tex` to select a paper.

```tex
\def\RamseyPaper{C0}
```

Choose `C0`, `C1`, `C2`, `C3`, `C4`, `C5`, `C5K`, `C5R` or `C6`. Compile with `overleaf.tex` open. The file loads the selected manuscript and directs BibTeX to its bibliography. If references from a previous selection persist, recompile from scratch.

For a project containing just one paper, copy the contents of that paper's `source/` directory into the root of a blank project. Keep `main.tex`, the other `.tex` files and `references.bib` together and select `main.tex` as the main document.

## Paper sources

Each directory under `papers/` contains a `paper.pdf` and a stand-alone `source/` directory. Use pdfLaTeX and BibTeX. For example, to build C3 locally with a standard TeX Live installation, run

```bash
(
    set -euo pipefail
    cd papers/C3/source
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
    bibtex main
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
)
```

The output is `papers/C3/source/main.pdf`. If the last log requests another pass, run pdfLaTeX again. The published PDFs were built with pdfTeX 1.40.22, BibTeX 0.99d, the `plain` bibliography style, Latin Modern, geometry, AMS packages, mathtools, array, microtype and hyperref. PDF metadata, font versions and line breaks can vary across installations.

## Check the files and the archived records

Use Python 3.10 or later, Bash, GNU coreutils and `cmp`. The scripts use only the Python standard library. Run the following in a fresh copy.

```bash
(
    set -euo pipefail
    sha256sum --quiet --strict --check SHA256SUMS
    python3 -IBS verification/check.py | cmp - verification/records.tsv
    python3 -IBS verification/controls.py | cmp - verification/controls.txt
    python3 -IBS verification/combined.py
    python3 -IBS verification/C0/check.py
    python3 -IBS verification/C0/examples.py | cmp - verification/C0/examples.txt
)
```

The checksum file covers all distributed files except itself. The record checker reconstructs the import closure of each of the 14 profiles and compares its inputs and acceptance records. The controls alter nine scratch records and require the checker to reject each change. `combined.py` matches the combined root and source list to the union of the 14 profiles. The final two commands run the C0 consistency checks (covering its 117-file Lean manifest, article cross-references, compiled inventories, edge-change records and claim correspondence) and deterministic finite examples. These commands are offline consistency checks. They use the supplied files as their reference and run no proof kernel.

To examine one profile or to check just its sources, use

```bash
python3 -IBS verification/check.py compiler
python3 -IBS verification/check.py --sources-only totalCost
```

## Set up Lean

The proof runs used x86-64 Linux, Python 3.13, [Elan](https://github.com/leanprover/elan), Git and the toolchain specified in [formal/lean-toolchain](formal/lean-toolchain). Profile replays also use GNU `time` at `/usr/bin/time` and bubblewrap with user namespaces enabled. Use a trusted checkout when executing build scripts or Lean code.

The [manifest](formal/lake-manifest.json) locks mathlib and eight transitive dependencies. The mathlib commit is `56a005855ea17e0b0958f73ec801ae140b0a1679`. From the repository root, a typical first setup is

```bash
(
    set -euo pipefail
    cd formal
    elan toolchain install leanprover/lean4:v4.35.0
    lean --version
    lake --version
    lake exe cache get
)
python3 -IBS verification/check.py --deps --sources-only
```

The default build target is `Ramsey`. The locked Lake configuration also declares test libraries used in separate checks. A profile provides its own negative test file.

The Lean commit is `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The dependency check compares each package commit and its tracked files with the manifest. The first download needs network access. The recorded runs reused the locked package cache. No local build products, downloaded dependencies or large proof exports are distributed here. Allow tens of gigabytes of free space for full replays, especially for the extra package copy made by the default check.

## Build and inspect C1–C6, C5K and C5R together

The shared [import root](formal/Ramsey.lean) combines the imports of all 14 profiles. From the repository root, run

```bash
(
    set -euo pipefail
    export LEAN_NUM_THREADS=3
    (cd formal && lake build Ramsey)
    mkdir -p .cache
    out=$(mktemp -d "$PWD/.cache/combined-XXXXXXXX")
    python3 -IBS verification/combined.py --inspect "$out/results"
    python3 -IBS verification/make_index.py "$out/results" | cmp - verification/INDEX.md
    python3 -IBS verification/appendix_index.py "$out/results" | cmp - verification/NAMES.md
)
```

The inspector needs a new output directory. It reads the compiled environment, checks 285 distinct theorem types and their owner modules against the separate records, and audits the local declarations and axiom dependencies. For an explicit export and kernel replay as well, append `--replay` to the `combined.py` command, using a fresh output path. That step writes the full export and can take substantially longer than inspection. It also saves the export audit, the full kernel log and a short report in the same directory. Compare the counts, digest and kernel decisions in that report with the [joint replay record](verification/combined.txt).

## Replay one profile from two fresh builds

`compiler`, from C2, is the smallest profile with ten local modules. Even this profile can take hours to replay. The [recorded default check](verification/compiler/proof/B-default.log) took about 3 hours and 43 minutes on the machine used for that run. Replace its name with any entry in the [profile table](VERIFICATION.md#verification-profiles). Each staging directory starts without local project objects. Both builds share the same pinned external packages. Run from the repository root.

```bash
(
    set -euo pipefail
    export LEAN_NUM_THREADS=3
    v="$PWD/verification"
    p=compiler
    mkdir -p .cache
    d=$(mktemp -d "$PWD/.cache/replay-$p-XXXXXXXX")
    printf 'Run directory %s\n' "$d"
    python3 -IBS "$v/check.py" --sources-only --deps "$p"
    for side in A B
    do
        bash "$v/build.sh" "$p" "$d/$side"
        bash "$v/inspect.sh" "$p" "$d/$side" >"$d/$side/inspect.log" 2>&1
        bash "$v/replay.sh" "$p" "$d/$side" >"$d/$side/replay.log" 2>&1
    done
    bash "$v/compare.sh" "$p" "$d/A" "$d/B" >"$d/A/compare.log" 2>&1
    bash "$v/replay.sh" "$p" "$d/B" default >"$d/B/default.log" 2>&1
    tail -n 1 "$d"/{A,B}/replay.log "$d/A/compare.log" "$d/B/default.log"
)
```

1. [build.sh](verification/build.sh) assembles the files in [stage.py](verification/stage.py), checks a true and a false example, and builds the positive and negative roots. An error about `0 = 1` is expected in the negative example.
2. [inspect.sh](verification/inspect.sh) checks each theorem against its named goal and reads the inventory, signatures and axiom reports. See [audit.py](verification/audit.py) for the checks.
3. [replay.sh](verification/replay.sh) exports all distinct local declarations and their dependencies, checks the export, requires the comparator to reject a deliberately added hypothesis and runs `lake check --from-export … --paranoid`. The wrapper exits successfully only when the controls and all six kernel checks pass. The individual modes `export`, `negative` and `kernels` can also be run in that order.
4. [compare.sh](verification/compare.sh) compares the twelve outputs byte for byte. It then runs the comparator on the two independently generated exports.
5. The final `default` mode makes a separate copy of the pinned dependencies and runs `lake check` without an explicit export.

Compare the results with the [profile records](verification/records.tsv), especially `types.txt`, `inspection.txt`, `axioms.txt`, and the export digest in `summary.json`. Expect times, local paths and resource figures in newly generated logs to differ.

## Replay C0 and its edge-change proof

C0 uses the same locked Lean 4.35.0 toolchain and mathlib package cache in `formal/`. Its [replay script](verification/C0/replay.sh) stages C0's exact 117-file Lean input (113 shared files from `formal/` plus four C0 configuration files from `verification/C0/`) into a fresh directory under `.cache/`, verifies [formal.sha256](verification/C0/formal.sha256), and runs the build, inspection, comparator, export and paranoid kernel checks.

```bash
export LEAN_NUM_THREADS=3
bash verification/C0/replay.sh all
```

To run the edge-change proof for Corollary 7.3 against a staged C0 build directory `$C0_DIR` (printed on the first line of `verification/C0/replay.sh build`), run

```bash
LEAN_NUM_THREADS=3 bash verification/C0/resilience/replay.sh "$C0_DIR"
```

See the [C0 verification report](verification/C0/VERIFICATION.md) for the exact scopes, declaration counts and recorded digests.
