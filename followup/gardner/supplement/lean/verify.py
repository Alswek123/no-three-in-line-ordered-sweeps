"""Offline clean build with Lean 4.19.0 and secondary replay in the kernel."""
from pathlib import Path
import os, re, shutil, subprocess, tempfile
ROOT = Path(__file__).resolve().parent
# Prefer an explicit Mathlib v4.19.0 environment, as supplied by lake env.
LEAN = os.environ.get("GARDNER_LEAN") or shutil.which("lean")
if not LEAN:
    raise SystemExit("Set GARDNER_LEAN to the Lean 4.19.0 executable")
if not os.environ.get("LEAN_PATH"):
    raise SystemExit("Run lake env python -B -X utf8 /path/to/verify.py in a built Mathlib v4.19.0 project")
DEPS = [Path(p).resolve() for p in os.environ["LEAN_PATH"].split(os.pathsep)
        if p and Path(p).resolve() != ROOT]
ROOTS = ("GardnerBounds", "Planting")

def verify(tmp):
    env = dict(os.environ, LEAN_NUM_THREADS="1", LEAN_PATH=os.pathsep.join(map(str,[tmp,*DEPS])))
    def run(*args):
        r = subprocess.run([LEAN,"-j","1","-s","32768",*args],cwd=tmp,env=env,
                           creationflags=getattr(subprocess,"BELOW_NORMAL_PRIORITY_CLASS",0),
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
        if re.search(r"\b(sorry|admit|axiom|native_decide|run_cmd|unsafe|extern|run_tac|implemented_by|opaque)\b",txt):
            raise ValueError("Forbidden token in "+m)
        deps = re.findall(r"^import\s+(\S+)",txt,re.M)
        for d in deps: visit(d)
        mods[m] = [d for d in deps if d in mods]
        (tmp/(m+".lean")).write_bytes(src)
    for root in ROOTS: visit(root)
    if len(mods) != 52 or {p.stem for p in ROOT.glob("*.lean")} != set(mods) | {"Replay", "Audit"}:
        raise RuntimeError("Unexpected module list")
    for m in mods:
        run("-o",m+".olean",m+".lean")
        print("Compiled",m,flush=True)
    for m in mods:
        name = m+".lean"
        if (ROOT/name).read_bytes() != (tmp/name).read_bytes(): raise RuntimeError("Source changed: "+name)
    shutil.copyfile(ROOT/"Audit.lean",tmp/"Audit.lean")
    shutil.copyfile(ROOT/"Replay.lean",tmp/"Replay.lean")
    out = run("Audit.lean")
    targets = ('Planting.prescribed', 'Planting.transfer', 'Planting.shadow_and_count',
               'Planting.pinned_bound', 'GardnerBounds.both_bounds', 'GardnerBounds.same_minimum', 'GardnerBounds.maximal_iff',
               'GardnerBounds.log_powers', 'MCap.minimum_rate', 'MCap.minimum_log_power',
               'MCap.minimum_littleO', 'MCap.finite_bound', 'MCap.all_large_boards_rate',
               'Fifths.gardner', 'Fifths.lattice_four_fifths', 'Fifths.grid_power', 'Fifths.minMax_attained', 'Fifths.integer_estimates', 'Fifths.lattice_estimates', 'Fifths.sparse_shadow', 'Fifths.shadow_decay', 'Fifths.shadow_power', 'Fifths.Jet.point_count', 'Fifths.Jet.model_exists', 'Fifths.Jet.test_ok', 'Fifths.Jet.test_unit', 'Fifths.Jet.cluster_van', 'Fifths.Jet.high_contact', 'Fifths.Small.low_model', 'Fifths.Jet.per_prime', 'Fifths.survivor', 'Fifths.mixed', 'Fifths.first_sieve', 'Fifths.finite_sieve', 'Fifths.det_weight_dvd', 'Fifths.interpolate', 'Fifths.curve_bridges', 'Fifths.conic_bound', 'Curve.bezout', 'Curve.finite_energy')
    expected = set(re.findall(r"^#print axioms (\S+)", (tmp/"Audit.lean").read_text(encoding="utf-8-sig"), re.M))
    audited = set(re.findall(r"^'((?:MCap|Fifths|Curve|GardnerBounds|Planting)\.\S+)' (?:depends on axioms:|does not depend on any axioms)",out,re.M))
    if not set(targets) <= expected or len(expected) != 676 or audited != expected:
        raise RuntimeError("Missing theorem audit")
    replay = run("--run","Replay.lean",*mods)
    if "PASS kernel replay" not in replay or any(("Replayed "+t+",") not in replay for t in targets):
        raise RuntimeError("Missing main replay")
    if set(re.findall(r"^Replayed ((?:MCap|Fifths|Curve|GardnerBounds|Planting)\.[^,]+),", replay, re.M)) != expected: raise RuntimeError("Incomplete replay")
    print("PASS clean verification",len(mods),"modules",flush=True)
if __name__ == "__main__":
    with tempfile.TemporaryDirectory(dir=ROOT,prefix="clean-") as folder:
        verify(Path(folder))
