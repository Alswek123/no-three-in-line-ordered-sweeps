"""Offline overlay for an incomplete prebuilt Mathlib. Existing object files are only read."""
from pathlib import Path
import os, re, sys, subprocess, concurrent.futures as cf
ROOT=Path(__file__).resolve().parent
BOOT=(ROOT/'../../../../lean4').resolve()
MATH=BOOT/'mathsrc/.lake'
LIB=MATH/'build/lib/lean'
DEST=ROOT/'work'/'lib'
LEAN=BOOT/'lean-4.19.0-windows/bin/lean.exe'
DEPS=[DEST,*(MATH/'packages').glob('*/.lake/build/lib/lean')]
def prepare():
    mods={}
    def path(m,ext):
        return Path(*m.split('.')).with_suffix(ext)
    def visit(m):
        if m in mods or (LIB/path(m,'.olean')).exists(): return
        src=MATH.parent/path(m,'.lean')
        text=src.read_text(encoding='utf8')
        deps=re.findall(r"^import\s+(Mathlib\.\S+)",text,re.M)
        for d in deps: visit(d)
        mods[m]=[d for d in deps if d in mods]
    visit('Mathlib.Data.Nat.Dist')
    visit('Mathlib.NumberTheory.Bertrand')
    visit('Mathlib.Data.Nat.Totient')
    visit('Mathlib.Data.ZMod.Basic')
    visit('Mathlib.Analysis.SpecificLimits.Normed')
    visit('Mathlib.Analysis.SpecialFunctions.Log.Basic')
    for src in (LIB/'Mathlib').rglob('*.olean'):
        dest=DEST/src.relative_to(LIB)
        if not dest.exists():
            dest.parent.mkdir(parents=True,exist_ok=True)
            os.link(src,dest)
    def compile(m):
        src=path(m,'.lean')
        dest=DEST/path(m,'.olean')
        if dest.exists(): return
        dest.parent.mkdir(parents=True,exist_ok=True)
        env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,DEPS)))
        assert not (LIB/path(m,'.olean')).exists()
        subprocess.run([LEAN,'-j','1','-s','32768','-o',dest,src],
            env=env,cwd=MATH.parent,check=True)
    done=set()
    pending={}
    with cf.ThreadPoolExecutor(max_workers=3) as pool:
        while len(done)<len(mods):
            for m,ds in mods.items():
                if len(pending)>=3: break
                if m not in done and m not in pending.values() and set(ds)<=done:
                    pending[pool.submit(compile,m)]=m
            for f in cf.wait(pending,return_when=cf.FIRST_COMPLETED).done:
                f.result()
                m=pending.pop(f)
                print(m,flush=True)
                done.add(m)
if __name__=='__main__': prepare()
