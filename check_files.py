"""Check the distribution and compare an optional clean proof build or finite run."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
E = ROOT / "evidence"


def require(ok, msg):
    if not ok:
        raise SystemExit(str(msg))


def check_hashes(manifest, base):
    names = set()
    for line in manifest.read_text("utf8").splitlines():
        h, n = line.split("  ", 1)
        path = base / n
        require(path.resolve().is_relative_to(base.resolve()) and not path.is_symlink()
                and path.is_file() and n not in names, f"Invalid or missing file {n}")
        require(sha256(path.read_bytes()).hexdigest() == h, f"Hash mismatch for {n}")
        names.add(n)
    print(f"{manifest.name} verified ({len(names)} files)")
    return names


def audit():
    src = check_hashes(E / "sources.sha256", ROOT)
    require(len(src) == 26, "Wrong number of inputs")
    code = "\n".join((ROOT / f).read_text("utf8") for f in src if f.startswith("Ruzsa/"))
    pairs = re.findall(r"^(noncomputable def|lemma|theorem) (\S+)", code, re.M)
    public = {"Ruzsa." + name for _, name in pairs}
    require(len(public) == 119 and sum(k == "noncomputable def" for k, n in pairs) == 23,
            "Unexpected public declarations")
    rows = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", (E / "audit.txt").read_text("utf8"))
    require(len(rows) == len(public) and {n for n, _ in rows} == public, "Axiom coverage")
    for n, axioms in rows:
        require(set(axioms.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, n)
    graph = {}
    for row in (E / "edges.tsv").read_text("utf8").splitlines()[1:]:
        mod, n, local, external = row.split("\t")
        require(n not in graph and mod.replace(".", "/") + ".lean" in src, n)
        graph[n] = set(local.split())
    require(len(graph) == 343 and public <= graph.keys(), "Direct dependency coverage")
    seen = set()
    for row in (E / "proofs.tsv").read_text("utf8").splitlines()[1:]:
        n, expected = row.split("\t")
        require(n in public and n not in seen, n)
        seen.add(n)
        todo, reached = [n], set()
        while todo:
            x = todo.pop()
            if x not in reached:
                reached.add(x)
                todo.extend(graph[x])
        deps = (reached & public) - {n}
        require(sorted(deps) == expected.split() and "Ruzsa.hr_liminf" not in deps, n)
    require(seen == public, "Transitive dependency coverage")
    pins = json.loads((ROOT / "lake-manifest.json").read_bytes())["packages"]
    pkgs = json.loads((ROOT / "DEPENDENCIES.json").read_bytes())["packages"]
    require(len(pins) == len(pkgs) == 9 and
            {(d["name"], d["url"], d["rev"]) for d in pins} ==
            {(d["package"], d["source"], d["commit"]) for d in pkgs}, "Package mismatch")
    print("9 pins, 343 constants, 119 public declarations, axiom and dependency reports OK")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--strict", action="store_true", help="reject extra files")
    ap.add_argument("--finite", action="store_true", help="rerun both sets of finite tests")
    ap.add_argument("--run", type=Path, help="output of verify.py")
    args = ap.parse_args()
    files = check_hashes(ROOT / "SHA256SUMS", ROOT)
    if args.strict:
        disk = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*") if p.is_file() or p.is_symlink()}
        require(disk == files | {"SHA256SUMS"}, "File list differs from distribution")
    audit()
    if args.run:
        run = args.run
        require((run / "build.txt").read_text("utf8").rstrip().endswith(" PASS"), "Incomplete run")
        check_hashes(run / "sources.sha256", run / "src")
        for name in ("sources.sha256", "audit.txt", "imports.txt", "edges.tsv", "proofs.tsv"):
            require((run / name).read_bytes() == (E / name).read_bytes(), f"Different {name}")
        print("Inputs, types, axioms, imports and dependencies match")
        objects = check_hashes(run / "objects.sha256", run / "obj")
        expected = {s.split("  ", 1)[1] for s in (E / "objects.sha256").read_text("utf8").splitlines()}
        require(objects == expected and len(objects) == 21, "Unexpected object list")
        same = (run / "objects.sha256").read_bytes() == (E / "objects.sha256").read_bytes()
        print("Object hashes match the reference platform" if same else "Object hashes differ from the reference platform")
    if args.finite:
        for name in ("finite", "examples"):
            result = subprocess.check_output([sys.executable, "-B", ROOT / "checks" / (name + ".py")])
            require(result.decode().splitlines() == (E / (name + ".txt")).read_text("utf8").splitlines(), name)
            print(name, "output matches")


if __name__ == "__main__":
    main()
