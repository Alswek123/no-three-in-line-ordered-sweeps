"""Exact same-colour line loads. Run with standard Python 3.10 or later."""
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))
import capacity

D = Q(1414213,10**6)
scale = 10**5


def require(p, msg):
    if not p:
        raise ValueError(msg)


def max_chord(h, b, a):
    """Full chord, measured along the major axis and divided by height b."""
    k = len(h)
    step = abs(a)
    if not step:
        require(b == 1, 'primitive axis')
        return max((Q(sum(row),k*scale),i) for i,row in enumerate(h))
    largest = (0,0)
    for c in range(min(0,-k*a)+1,k*b+max(0,-k*a)):
        # by = ax + c. All changes in cell lie on the mesh 1/step.
        total = 0
        for u in range(step*k):
            j = (a*(2*u+1)+2*step*c)//(2*b*step)
            if 0 <= j < k:
                total += h[u//step][j]
        largest = max(largest,(total,c))
    return Q(largest[0],k*scale*b*step),largest[1]


def check(path):
    require(0 < D and D**2 < 2, 'scale')
    k,h,_ = capacity.read(path)
    digest = sha256(Path(path).read_bytes().replace(b'\r\n',b'\n')).hexdigest()
    A = sum(map(sum,h))
    B = k*k*scale
    mass = D*A/(2*B)
    print('sha256',digest)
    print('k',k,'base',A,B,'monochrome',mass,'approx',float(mass))
    worst = Q()
    for b in range(1,6):
        for a in range(-b,b+1):
            if gcd(a,b) != 1:
                continue
            stride = 1 if (b+a)%2 == 0 else 2
            peak,c = max_chord(h,b,a)
            value = D*peak/stride
            print('direction',b,a,'stride',stride,'index',c,'upper',value)
            worst = max(worst,value)
    # Height >= 6, chord length in major coordinate <= 1.
    tail = Q(max(map(max,h)),6*scale)*D
    worst = max(worst,tail)
    print('height >= 6 upper',tail)
    require(worst < 2, 'not strictly below 2')
    print('PASS same-colour line bound',worst,float(worst))
    return k,A,B,mass,worst,digest


if __name__ == '__main__':
    check(sys.argv[1])
