"""A second exact audit using jumps and the reciprocal cubic.
No imports from the other checkers. Python 3.10 or newer.
"""
from pathlib import Path
from math import gcd
from itertools import combinations
from functools import lru_cache

here = Path(__file__).resolve().parent


def rootsign(x,y,z):
    # u=1/b in (10,11), u^3=8u^2+24u+12. Isolate any nonzero sign.
    l,d = 10,1
    while True:
        h = l+1
        L = x*d*d+min(y*d*l,y*d*h)+min(z*l*l,z*h*h)
        R = x*d*d+max(y*d*l,y*d*h)+max(z*l*l,z*h*h)
        if L>0 or R<0:
            return L>0
        m = 2*l+1
        d *= 2
        l = m if m**3<8*m*m*d+24*m*d*d+12*d**3 else m-1


class Num(tuple):
    __slots__ = ()

    def __new__(cls,x=0,y=0,z=0,d=1):
        assert d
        g = gcd(x,y,z,d)
        if d<0:
            g=-g
        return tuple.__new__(cls,(x//g,y//g,z//g,d//g))

    def __neg__(self):
        x,y,z,d=self
        return Num(-x,-y,-z,d)

    def __add__(s,t):
        x,y,z,d=s
        i,j,k,l=t
        return Num(x*l+i*d,y*l+j*d,z*l+k*d,d*l)

    def __sub__(s,t):
        x,y,z,d=s
        i,j,k,l=t
        return Num(x*l-i*d,y*l-j*d,z*l-k*d,d*l)

    def __mul__(s,t):
        x,y,z,d=s
        i,j,k,l=t
        A,B,C,D,E=x*i,x*j+y*i,x*k+y*j+z*i,y*k+z*j,z*k
        D += 8*E
        return Num(A+12*D,B+24*D+12*E,C+8*D+24*E,d*l)

    def __truediv__(s,t):
        return s*reciprocal(t)

    def __lt__(s,t):
        if s==t:
            return False
        return rootsign(*(t-s)[:3])

    def trace(s):
        x,y,z,d=s
        return Num(3*x+8*y+112*z,0,0,d)


@lru_cache(None)
def reciprocal(t):
    # Characteristic polynomial via traces. Verify by multiplication.
    q = t.trace()
    u = t*t
    v = u-q*t+(q*q-u.trace())*Num(1,0,0,2)
    a,b,c,d = v*t
    assert b==c==0 and a
    out = v*Num(d,0,0,a)
    assert out*t==one
    return out


zero,one,two = Num(),Num(1),Num(2)
b = Num(-24,-8,1,12)
a = Num(1,0,0,3)+Num(3)*b+two*b*b
q = two+two*b-a
m = (q-b)/two
n = m+b
c = q-one
r = one-n
w = Num(4)+Num(6)*b
assert w*w*w-Num(24)*w+Num(14)==zero and b*Num(0,1)==one
G = {'-':[(zero,b),(zero,a),(one-a,one),(c,one),(m,n),(zero,r),(zero,c),
          (b,m),(r,r+b)],
     '+':[(b,zero),(n,m),(one,c),(one,zero),(r,zero),(c,zero),(m,r),(one,b)]}


def ord4(p):
    x,y = p
    return (x,y,x+y,x-y)


def tags():
    for sign,ps in G.items():
        for i,j,k in combinations(range(len(ps)),3):
            x,y = ps[i]
            a,b = ps[j]
            c,d = ps[k]
            if (a-x)*(d-y)!=(b-y)*(c-x):
                yield sign+str(i)+str(j)+str(k)


def points(tag):
    return [G[tag[0]][int(s)] for s in tag[1:]]


def jumps(label):
    # Jump in the density and jump in the slope at each knot.
    out = {}
    for f,heights in enumerate(zip(*(ord4(p) for p in points(label)))):
        ch = min(f,2)

        def add(x,v,h):
            out[ch,x,0]=out.get((ch,x,0),zero)+v
            out[ch,x,1]=out.get((ch,x,1),zero)+h

        x,y,z = sorted(heights)
        H = two/(z-x)
        if x==y:
            add(x,H,-H/(z-x))
            add(z,zero,H/(z-x))
        elif y==z:
            add(x,zero,H/(z-x))
            add(z,-H,-H/(z-x))
        else:
            A,B = H/(y-x),H/(z-y)
            add(x,zero,A)
            add(y,zero,-A-B)
            add(z,zero,B)
    return out


def jumpsystem(names):
    cols = [jumps(t) for t in names]
    obj = {(k,x,0):v for k in range(2) for x,v in [(zero,one),(one,-one)]}
    obj.update({(2,x,0):v for x,v in [(-a,one),(-b,-one),(b,one),(q,-one)]})
    keys = sorted(set(obj).union(*cols))
    assert len(keys)==68
    return [[c.get(k,zero) for c in cols]+[obj.get(k,zero)] for k in keys]


def readnum(items):
    i,j,k,h = map(int,items)
    return (Num(i)+Num(j)*w+Num(k)*w*w)/Num(h)

def basic(M,J,cost):
    # Ordinary elimination on all 68 rows, including the target column,
    # and a single additional cost row. Reduce costs on every column.
    A = [row[:] for row in M]+[cost+[zero]]
    for k,col in enumerate(J):
        h = next(i for i in range(k,len(M)) if A[i][col]!=zero)
        A[k],A[h] = A[h],A[k]
        d = reciprocal(A[k][col])
        A[k] = r = [v*d for v in A[k]]
        nonzero = [(j,z) for j,z in enumerate(r) if z!=zero]
        for u in A[k+1:]:
            x = u[col]
            if x!=zero:
                for j,z in nonzero:
                    u[j] = u[j] - x*z
    assert all(x==zero for row in A[len(J):-1] for x in row)
    assert all(not x<zero for x in A[-1][:-1])
    vals = [zero]*len(cost)
    for i in reversed(range(len(J))):
        row = A[i]
        v = row[-1]-sum((row[h]*vals[h] for h in J[i+1:]),zero)
        assert zero<v
        vals[J[i]] = v
    assert sum(vals,zero)==one
    assert all(sum((row[h]*vals[h] for h in J),zero)==row[-1] for row in M)
    assert sum((cost[h]*vals[h] for h in J),zero)==-A[-1][-1]
    return -A[-1][-1]


def audit31(M,names,path):
    weights = {}
    for line in path.read_text(encoding='ascii').splitlines():
        parts = line.split()
        assert len(parts)==28
        L = [readnum(parts[i:i+4]) for i in range(0,28,4)]
        pts = list(zip(L[1::2],L[2::2]))
        tag, = [name for name in names if points(name)==pts]
        assert tag not in weights and zero<L[0]
        weights[tag]=L[0]
    assert len(weights)==31 and sum(weights.values(),zero)==one
    for row in M:
        assert sum((row[names.index(t)]*v for t,v in weights.items()),zero)==row[-1]
    print('PASS reciprocal cubic, 31 triangles, all 68 jump equations')


def run():
    names = list(tags())
    assert len(names)==130
    M = jumpsystem(names)
    audit31(M,names,here/'lean'/'triangles31.txt')
    opt = {k:readnum(v) for k,*v in (s.split() for s in
           (here/'bounds17.txt').read_text(encoding='ascii').splitlines())}
    configs = (here/'extreme.txt').read_text(encoding='ascii').splitlines()
    assert len(configs)==len(opt)==17
    for row in configs:
        k,*J = row.split()
        assert len(J)==31
        costs = [one if k[0]==s[0] and k[1] in s[1:] else zero for s in names]
        val = basic(M,[names.index(t) for t in J],costs)
        assert val==opt.pop(k) and one<Num(180)*val
    assert not opt
    print('PASS jump elimination, 17 matching exact optima, each above 1/180')


if __name__=='__main__':
    run()
