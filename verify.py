"""Replay the project in a fresh source tree, against a read-only package cache."""
from pathlib import Path
from hashlib import sha256
from datetime import datetime, timezone
import argparse, json, os, platform, re, shutil, subprocess, sys, time

ROOT = Path(__file__).resolve().parent
def ensure(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def save(p, text):
    p.write_bytes(text.encode("utf8"))

def now():
    return datetime.now(timezone.utc).isoformat(timespec="seconds")

def sources():
    deps = {}
    names = set()
    for p in sorted((ROOT / "Ruzsa").glob("*.lean")) + [ROOT / "Ruzsa.lean"]:
        src = p.read_text(encoding="utf8")
        code = re.sub(r"/-.*?-/|--[^\n]*", "", src, flags=re.S)
        ensure(not re.search(r"\b(sorry|admit|axiom|unsafe|opaque|native_decide|implemented_by|sorryAx|extern|run_cmd|run_tac|elab|macro)\b", code), p)
        name = ".".join(p.relative_to(ROOT).with_suffix("").parts)
        deps[name] = [n for n in re.findall(r"^import (\S+)", src, re.M) if not n.startswith("Mathlib.")]
        names.update("Ruzsa."+n for n in re.findall(r"^(?:noncomputable def|lemma|theorem) (\S+)", src, re.M))
    order = []
    def visit(n):
        if n not in order:
            for d in deps[n]:
                visit(d)
            order.append(n)
    visit("Ruzsa")
    ensure(set(order) == set(deps), "unreachable Lean files")
    return order, names

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    ap.add_argument("--packages", type=Path, default=ROOT/".lake/packages")
    ap.add_argument("--out", type=Path, required=True, help="new run directory")
    a = ap.parse_args()
    lean = Path(shutil.which(a.lean) or a.lean).resolve(strict=True)
    packages = a.packages.resolve(strict=True)
    out = a.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    tree, obj = out/"src", out/"obj"
    tree.mkdir()
    obj.mkdir()
    log = out/"build.txt"
    def record(s):
        print(s, flush=True)
        with log.open("a",encoding="utf8",newline="\n") as f:
            f.write(s+"\n")
    record(now()+"  "+platform.platform()+" Python "+platform.python_version())
    order, names = sources()
    inputs = ["lean-toolchain","lake-manifest.json","lakefile.toml","Audit.lean","verify.py"]
    inputs += [n.replace(".", "/")+".lean" for n in order]
    for n in inputs:
        (tree/n).parent.mkdir(exist_ok=True)
        shutil.copyfile(ROOT/n,tree/n)
    save(out/"sources.sha256","".join(digest(tree/n)+"  "+n+"\n" for n in sorted(inputs)))
    record("Source manifest SHA256 "+digest(out/"sources.sha256"))
    libs = []
    pins = json.loads((tree/"lake-manifest.json").read_bytes())["packages"]
    for d in pins:
        p = packages/d["name"]
        head = subprocess.check_output(["git","-C",str(p),"rev-parse","HEAD"],text=True).strip()
        ensure(head==d["rev"],p)
        lib = p/".lake/build/lib/lean"
        record(d["name"]+" "+head+(" [library]" if lib.is_dir() else " [no library]"))
        if lib.is_dir():
            ensure(not (lib/"Ruzsa.olean").exists() and not (lib/"Ruzsa").exists(),lib)
            libs.append(lib)
    env = os.environ.copy()
    for k in ("LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","LEAN_NUM_THREADS"):
        env.pop(k,None)
    env["LEAN_PATH"] = os.pathsep.join(map(str, [obj,*libs]))
    def run(args):
        t = time.monotonic()
        p = subprocess.run([lean,*args],cwd=tree,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        s = p.stdout.decode("utf-8").replace("\r\n","\n")
        record("lean "+" ".join(str(x).replace(str(obj),"<obj>") for x in args)
               +f"   exit={p.returncode}  {time.monotonic()-t:.3f}s")
        if p.returncode:
            save(out/"failed.txt",s)
            raise RuntimeError(s[-1800:])
        return s
    v = run(["--version"]).strip()
    record(v+" SHA256(executable) "+digest(lean))
    ensure("version 4.19.0," in v and "6caaee842e94" in v,v)
    ensure(not list(obj.iterdir()),"nonempty initial output")
    record("Initial project object count 0. LEAN_PATH = <obj> then listed library directories only.")
    opts = ["-j1","-s","65536","-DwarningAsError=true"]
    for n in order:
        src = n.replace(".","/")+".lean"
        o = obj/(n.replace(".","/")+".olean")
        o.parent.mkdir(exist_ok=True)
        msg = run([*opts,"-o",o,src])
        if msg.strip():
            record(msg)
    save(out/"objects.sha256","".join(digest(o)+"  "+o.relative_to(obj).as_posix()+"\n"
                                       for o in sorted(obj.rglob("*.olean"))))
    check(run([*opts,"Audit.lean"]),out,names,order,record)
    record(now()+" PASS")

def check(s,out,names,order,record):
    edges, text, modules, graph = [],[],[],{}
    for l in s.splitlines():
        if l.startswith("EDGE\t"):
            _,mod,n,inside,ext = l.split("\t")
            ensure(mod in order and n not in graph,n)
            graph[n] = inside.split()
            edges.append("\t".join((mod,n,inside,ext)))
        elif l.startswith("MODULE\t"):
            modules.append(l.split("\t")[1])
        else:
            text.append(l)
    ensure({m for m in modules if m.startswith("Ruzsa")}==set(order),"import mismatch")
    save(out/"imports.txt","\n".join(sorted(modules))+"\n")
    save(out/"edges.tsv","module\tname\tproject\texternal\n"+"\n".join(sorted(edges))+"\n")
    typ = "\n".join(text)+"\n"
    save(out/"audit.txt",typ)
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",typ)
    ensure(len(rows)==len(names) and {n for n,_ in rows}==names,("audit coverage",len(rows),names-{n for n,_ in rows}))
    ensure(names<=graph.keys(),names-graph.keys())
    allowed = {"propext","Classical.choice","Quot.sound"}
    for n,x in rows:
        ensure({v.strip() for v in x.split(",") if v.strip()}<=allowed,(n,x))
    def reach(n):
        todo,visited = [n],set()
        while todo:
            x = todo.pop()
            if x not in visited:
                visited.add(x)
                todo.extend(graph[x])
        return sorted((visited & names)-{n})
    save(out/"proofs.tsv","public_name\ttransitive_public_dependencies\n"+
         "".join(n+"\t"+" ".join(reach(n))+"\n" for n in sorted(names)))
    for f in ("audit.txt","edges.tsv","proofs.tsv","imports.txt"):
        record(f+" SHA256 "+digest(out/f))
    record(f"{len(names)} public declarations including definitions, {len(graph)} project constants, {len(modules)} modules")
    record("All reported axioms are in {propext, Classical.choice, Quot.sound}.")

if __name__=="__main__":
    main()

