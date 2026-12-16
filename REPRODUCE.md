# Reproducing the paper and proofs

Work in the directory containing [lakefile.toml](lakefile.toml). Run Python commands with Python 3.10 or later, without optimization. All distributed Python scripts use the standard library. No other Discovery Lab repository is needed.

## Check the distribution

```sh
python -B check_files.py
python -B check_files.py --finite
```

The first command checks [SHA256SUMS](SHA256SUMS), the source manifest, declaration coverage and the recorded dependency and axiom reports. The second also runs the [finite tests](checks/finite.py) and [examples](checks/examples.py) and compares their output with [finite.txt](evidence/finite.txt) and [examples.txt](evidence/examples.txt). Use `--strict` on a freshly extracted copy to reject unlisted files, including build products. Normal checks verify the listed files only. A checksum establishes agreement with the manifest. Its provenance must be checked separately.

The finite tests include all nonempty subsets of four small abelian groups and a ten-element integer interval, plus eight selected sets. They cover 6,147 sets and 34,593 single deletions. For the deletion of a singleton the test program uses zero for the empty set's difference deficit. The paper stops at a singleton. In the diagnostic output, “original rounded sums” uses the weaker term with $3j-2$ in both radicands. The separate strengthened test uses $2j$ on the difference side as in (8). These computations are independent of the proofs.

## Prepare the libraries

Install Git and the elan toolchain manager. The [toolchain file](lean-toolchain) selects Lean 4.19.0. The [manifest](lake-manifest.json) fixes mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and eight further packages. Use the supplied manifest without updating it. On Windows, prefer a short checkout path. From a new checkout with internet access, the usual Lake commands are

```sh
lean --version
lake exe cache get
lake build Ruzsa
lake env lean -j1 -s 65536 -DwarningAsError=true Audit.lean
```

The first steps require access to the toolchain, Git repositories and mathlib cache. If necessary, build the pinned libraries locally. The [audit program](Audit.lean) imports the library after the proof modules have been built. It prints types, axioms, direct dependencies and module names. The following separate procedure also checks coverage and the list of permitted axioms automatically.

## Rebuild in a fresh directory

With Git on PATH and the pinned packages and their compiled libraries in `.lake/packages`, use the physical compiler from `lean --print-prefix` (under `bin`). In a POSIX shell run

```sh
python -B verify.py --lean "$(lean --print-prefix)/bin/lean" --out .runs/local
python -B check_files.py --run .runs/local
```

In PowerShell the corresponding commands are

```powershell
$compiler = Join-Path (lean --print-prefix) 'bin/lean.exe'
python -B verify.py --lean $compiler --out .runs/local
python -B check_files.py --run .runs/local
```

To use a prepared cache elsewhere, pass `--packages` to [verify.py](verify.py) with the directory containing the Git checkouts of `mathlib`, `batteries` and the other packages. Each run needs a new output path. The verifier checks all nine Git revisions and the compiler version, copies the 26 inputs, starts with no project objects and sets `LEAN_PATH` to this run's objects and the dependency libraries. It builds the 21 modules in import order using one Lean worker, with warnings treated as errors, and then runs the audit.

`check_files.py --run` compares the source, type, axiom, import and dependency reports with the supplied records. It checks the new object files against their own manifest and reports whether the object hashes also match the reference platform. Object bytes and pretty-printed output can vary across systems. Investigate any discrepancy before relying on a comparison.

## Evidence and limits

- [Build](evidence/build.txt), [replay](evidence/replay.txt) and [comparison](evidence/comparison.txt) document two clean builds on one Windows host with the same compiler and prebuilt external libraries. A further run from this distribution reproduced all six manifests and reports, including the [object hashes](evidence/objects.sha256). The tested route used the direct compiler with an existing dependency cache. A fresh network installation and a full rebuild of mathlib were outside these checks.
- The [source hashes](evidence/sources.sha256) include the audit and verifier. [Imports](evidence/imports.txt) records loaded modules. [Direct dependencies](evidence/edges.tsv) includes private and generated declarations. [Public dependencies](evidence/proofs.tsv) follows those edges transitively. A module import alone does not identify a proof dependency.
- The environment scan covers 343 project constants and rejects project axioms, unsafe declarations and placeholders in bodies. The [type and axiom report](evidence/audit.txt) covers 23 public definitions and 96 public theorems. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The [statement map](STATUS.md) distinguishes the conditional historical comparison from the main proofs.
- These checks trust the toolchain, the installed libraries and the formal definitions. Git revisions do not authenticate compiled caches. No separate proof kernel or external peer review is implied.

## Build the paper

Use TeX Live with pdfLaTeX, BibTeX, `amsart`, `amsplain`, Latin Modern, AMS fonts, microtype and hyperref. The [build script](paper/build.py) copies [main.tex](paper/main.tex) and [references.bib](paper/references.bib) to a temporary directory, runs pdfLaTeX, BibTeX and three more pdfLaTeX passes, checks the final logs and compares with the [distributed PDF](paper/ruzsa-sumset-deficits.pdf).

```sh
python -B paper/build.py
```

The recorded build used TeX Live 2024, pdfTeX 1.40.26 and BibTeX 0.99d. The PDF timestamp is fixed at the first edition’s build date, 13 December 2026, 00:00 UTC. It does not record the time of publication. Other TeX installations can give different bytes. To retain a local PDF and logs without overwriting the supplied file, run

```sh
python -B paper/build.py --output .runs/paper.pdf --logs .runs/tex
```
