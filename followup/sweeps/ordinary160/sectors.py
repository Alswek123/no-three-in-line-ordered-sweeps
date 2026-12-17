"""Compute or reproduce every angular inequality for v160.dat."""
import os,sys,subprocess,time,hashlib
from pathlib import Path
base=Path(__file__).resolve().parent
table=base/'v160.dat'
digest='601f729959721039814cd3906e85802f4ec5e40140bda44a66307cfc56495448'
parts=32
d0=20
n0=2240

def run(exe,threads,folder,start=31,stop=0):
 if hashlib.sha256(table.read_bytes().replace(b'\r\n',b'\n')).hexdigest()!=digest: raise ValueError('wrong table')
 folder=Path(folder)
 folder.mkdir(exist_ok=True,parents=True)
 t0=time.perf_counter()
 for j in range(start,stop-1,-1):
  begin=time.perf_counter()
  cmd=[str(Path(exe).resolve()),str(table),str(threads),str(d0),str(n0),'8192',str(parts),str(j)]
  print(time.strftime('%Y-%m-%d %H:%M:%S'),"begin",j,flush=True)
  opts={'creationflags':subprocess.BELOW_NORMAL_PRIORITY_CLASS} if sys.platform=='win32' else {}
  with subprocess.Popen(cmd,text=True,stdout=subprocess.PIPE,**opts) as p:
   results=[]
   for line in p.stdout:
    print(line.strip(),flush=True)
    results.append(line.strip().split(" elapsed ")[0])
   rc=p.wait()
   if rc!=0 or not results or not results[-1].startswith("PASS triangles"):
    raise RuntimeError((j,rc))
  (folder/f'sector{j:02d}.txt').write_bytes(('\n'.join(results)+'\n').encode('ascii'))
  print(time.strftime('%Y-%m-%d %H:%M:%S'),"complete",j,round(time.perf_counter()-begin,2),"total",round(time.perf_counter()-t0,2),flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3],*map(int,sys.argv[4:]))
