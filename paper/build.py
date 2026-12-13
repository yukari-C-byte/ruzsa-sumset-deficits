"""Build the manuscript in a fresh directory and check the distributed PDF."""
from pathlib import Path
from tempfile import TemporaryDirectory
from hashlib import sha256
import argparse
import os
import shutil
import subprocess


def build():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path,
                        help="write a clean build here instead of comparing bytes")
    parser.add_argument("--logs", type=Path, help="retain the final TeX and BibTeX records")
    args = parser.parse_args()
    src = Path(__file__).resolve().parent
    env = dict(os.environ, SOURCE_DATE_EPOCH="1797120000", FORCE_SOURCE_DATE="1", TZ="UTC")
    tex = ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode", "main.tex"]
    with TemporaryDirectory(prefix="sumsets-") as tmp:
        work = Path(tmp)
        for name in ["main.tex", "references.bib"]:
            shutil.copyfile(src / name, work / name)
        for tool in ("pdflatex", "bibtex"):
            print(subprocess.check_output([tool, "--version"]).splitlines()[0].decode())
        for cmd in [tex, ["bibtex", "main"], tex, tex, tex]:
            proc = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            if proc.returncode:
                raise SystemExit(proc.stdout.decode(errors="replace")[-2500:])
            print("OK", *cmd)
        if args.logs:
            args.logs.mkdir(parents=True, exist_ok=True)
            for ext in ("aux", "bbl", "blg", "log", "out"):
                shutil.copyfile(work / ("main." + ext), args.logs / ("main." + ext))
        problems = []
        for name in ("main.log", "main.blg"):
            for line in (work / name).read_text("utf8", errors="replace").splitlines():
                if any(x in line.lower() for x in (
                        "warning:", "warning--", "pdftex warning", "underfull", "overfull",
                        "missing character", "undefined references", "multiply defined",
                        "rerun to get")):
                    problems.append(line)
                if line.startswith("Output written"):
                    print(line)
        if problems:
            raise SystemExit("\n".join(problems))
        data = (work / "main.pdf").read_bytes()
        print("Clean final logs. SHA256", sha256(data).hexdigest())
        if args.output:
            args.output.parent.mkdir(exist_ok=True, parents=True)
            args.output.write_bytes(data)
        elif data != (src / "ruzsa-sumset-deficits.pdf").read_bytes():
            raise SystemExit("PDF bytes differ. Check the TeX distribution, fonts and version.")
        else:
            print("Byte-identical to the accompanying PDF.")


if __name__ == "__main__":
    build()
