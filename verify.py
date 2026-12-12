"""Quick integer checks. Optionally replay every pivot using a local executable."""
import hashlib
from pathlib import Path
import subprocess
import sys
from fractions import Fraction
import capacity, ceiling, ordered, relax

base=Path(__file__).resolve().parent
witness={
    'upper.dat': '3c78ec0fbeb587334f8c033065f8615422549ff16ab7c603cee68bf3c396710e',
    'v60.dat': '556faafbde01fd86f0000b02070cba5ac26b8208ed6979440208c42a813afc9b',
    'ring32.dat':'8feffc180029a9851545faeb3f68030935c58d61723ae0f64ef8d31de864f699',
}
def require(value,reason):
    if not value:raise ValueError(reason)

def replay(executable,threads):
    expected=(base/'angular.txt').read_text().splitlines()
    require(1<=threads<=64,'number of threads')
    cmd=[str(Path(executable).resolve()),str(base/'v60.dat'),str(threads),'16','2304','8192']
    with subprocess.Popen(cmd,text=True,stdout=subprocess.PIPE) as p:
        got=[]
        for line in p.stdout:
            print(line.strip(),flush=True)
            got.append(line.strip().split(' elapsed ')[0])
        require(p.wait()==0,'checker exited unsuccessfully')
    require(got==expected,'replay differs from reference transcript')
    require(got[-1].startswith('PASS triangles '),'no PASS')
    print('PASS full replay matches all recorded integers')

if __name__=='__main__':
    if len(sys.argv) not in (1,3):raise SystemExit("usage: python verify.py [path_to_checker threads]")
    for f,value in witness.items():
        data=(base/f).read_bytes().replace(b'\r\n',b'\n')
        require(hashlib.sha256(data).hexdigest()==value,'unexpected input '+f)
    mass,cap=capacity.check(base/'v60.dat')
    require(mass==Fraction(46980007,30000000) and cap<2,'mass or line load')
    ceiling.verify(base/'upper.dat')
    ordered.check(base/'upper.dat')
    relax.check(base/'ring32.dat')
    if len(sys.argv)==3:
        replay(sys.argv[1],int(sys.argv[2]))
    else:
        print('Quick checks passed. No angular replay requested.')
