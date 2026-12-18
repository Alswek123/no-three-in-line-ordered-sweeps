"""Offline clean build with Lean 4.19.0 and secondary replay in the kernel."""
from pathlib import Path
import os, re, shutil, subprocess, tempfile, concurrent.futures as cf
ROOT = Path(__file__).resolve().parent
BOOT = (ROOT / "../../../../lean4").resolve()
LEAN = BOOT / "lean-4.19.0-windows/bin/lean.exe"
MATH = BOOT / "mathsrc/.lake"
DEPS = [MATH / "build/lib/lean", *(MATH / "packages").glob("*/.lake/build/lib/lean")]
LEAN = os.environ.get("DENSE_LEAN") or (str(LEAN) if LEAN.is_file() else shutil.which("lean"))
if not LEAN:
    raise SystemExit("Set DENSE_LEAN to the path of the Lean 4.19.0 executable")
if not DEPS[0].is_dir() or os.environ.get("DENSE_EXTERNAL"):
    DEPS = [Path(p).resolve() for p in os.environ.get("LEAN_PATH","").split(os.pathsep)
            if p and Path(p).resolve() != ROOT]
elif any(not (DEPS[0]/p).is_file() for p in ("Mathlib/NumberTheory/Bertrand.olean","Mathlib/Data/Nat/Dist.olean")):
    from prepare import prepare, DEST
    if any(not (DEST/p).is_file() for p in ("Mathlib/NumberTheory/Bertrand.olean","Mathlib/Data/Nat/Dist.olean")): prepare()
    DEPS[0] = DEST
WORKERS = int(os.environ.get("DENSE_JOBS","3"))
FINAL = "Dense"
def verify(tmp):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str,[tmp,*DEPS])))
    def run(*args):
        r = subprocess.run([LEAN,"-j","1","-s","32768",*args],cwd=tmp,env=env,
                           stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding="utf-8",errors="replace")
        if r.stdout: print(r.stdout,end="",flush=True)
        r.check_returncode()
        if any(x in r.stdout for x in ("sorryAx","warning:","error:","PANIC")):
            raise RuntimeError("Unclean output")
        return r.stdout
    if "version 4.19.0" not in run("--version"): raise RuntimeError("Wrong Lean version")
    mods = {}
    def visit(m):
        if m in mods or m.startswith("Mathlib."): return
        if not m.isidentifier(): raise ValueError(m)
        src = (ROOT/(m+".lean")).read_bytes()
        txt = src.decode("utf-8-sig")
        if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|extern|run_tac|implemented_by|opaque)\b",txt):
            raise ValueError("Forbidden token in "+m)
        deps = re.findall(r"^import\s+(\S+)",txt,re.M)
        for d in deps: visit(d)
        mods[m] = [d for d in deps if d in mods]
        (tmp/(m+".lean")).write_bytes(src)
    done = set()
    def build(*roots):
        for m in roots: visit(m)
        running = {}
        with cf.ThreadPoolExecutor(max_workers=WORKERS) as pool:
            while len(done) < len(mods):
                for m, deps in mods.items():
                    if len(running) >= WORKERS: break
                    if m not in done and m not in running.values() and all(d in done for d in deps):
                        running[pool.submit(run,"-o",m+".olean",m+".lean")] = m
                if not running: raise RuntimeError("Missing dependency")
                for f in cf.wait(running,return_when=cf.FIRST_COMPLETED).done:
                    f.result()
                    m = running.pop(f)
                    done.add(m)
                    print("Compiled",m,flush=True)
    build(FINAL)
    for m in mods:
        name = m+".lean"
        if (ROOT/name).read_bytes() != (tmp/name).read_bytes(): raise RuntimeError("Source changed: "+name)
    shutil.copyfile(ROOT/"Audit.lean",tmp/"Audit.lean")
    shutil.copyfile(ROOT/"Replay.lean",tmp/"Replay.lean")
    out = run("Audit.lean")
    targets = ("Dense.dense_log_false","Dense.conjecture52_height_false",
               "Dense.conjecture52_energy_false","Dense.all_large_boards_both")
    if any(t not in out for t in targets) or out.count("depends on axioms:") != 65:
        raise RuntimeError("Missing theorem audit")
    replay = run("--run","Replay.lean",*mods)
    if "PASS kernel replay" not in replay or any(("Replayed "+t+",") not in replay for t in targets):
        raise RuntimeError("Missing main replay")
    if replay.count("Replayed Dense.") != 65: raise RuntimeError("Incomplete replay")
    print("PASS clean verification",len(mods),"modules",flush=True)
if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT,prefix="clean-") as folder:
        verify(Path(folder))
