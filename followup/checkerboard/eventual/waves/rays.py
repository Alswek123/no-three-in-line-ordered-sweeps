"""Optional second lower test. Check each line from its earliest occupied point.

No calls to the other verification scripts. The quadratic loop can take
several minutes on the two large boards. Only the standard library is used.
"""
from fractions import Fraction
from math import gcd
from pathlib import Path


expected = {
    5: '8', 81:'823984/6453',161:'432334/1703',189:'3770844/12653',
    241:'13232804/34823',293:'10464975/22651',321:'41991480/82961',
    397:'97357252/155523',501:'161324364/204211',709:'5893871588/5271951',
    865:'63502891/46558',931:'4304992552/2932511'
}


def points(n):
    if n==5:
        return 1,[(0,1,1),(0,3,1),(1,0,1),(1,4,1),(3,0,1),(3,4,1),(4,1,1),(4,3,1)]
    raw = Path(__file__).with_name('board'+str(n)+'.txt').read_text(encoding='ascii').splitlines()
    m,e,k,D = map(int,raw[0].split())
    if m != n or k<=0 or D<=0:
        raise ValueError('header')
    z={}
    for row in raw[1:]:
        i,j,t=row.split()
        key=int(i),int(j)
        if key in z:
            raise ValueError('repetition')
        z[key]=D if t=='*' else int(t)
    used=set()
    p=[]
    for i in range(n):
        for j in range(n):
            u,v=abs(i-n//2),abs(j-n//2)
            key=max(u,v),min(u,v)
            if key in z:
                used.add(key)
                p.append((i,j,z[key]))
    if len(used)!=len(z):
        raise ValueError('representative')
    return k*D,p


def ray(n):
    D,p = points(n)
    e = int(n in (5,865,931))
    if not all(0<=i<n and 0<=j<n and (i+j)%2==e and 0<t<=D for i,j,t in p):
        raise ValueError('colour, coordinates or cap')
    if len(set((i,j)for i,j,t in p))!=len(p):
        raise ValueError('repetition')
    total=Fraction(sum(t for i,j,t in p),D)
    if total!=Fraction(expected[n]):
        raise ValueError('mass')
    p.sort()
    for i,(x,y,t) in enumerate(p):
        rays={}
        for u,v,z in p[i+1:]:
            a,b=u-x,v-y
            d=gcd(a,b)
            k=(a//d,b//d)
            rays[k]=rays.get(k,0)+z
        if t+max(rays.values(),default=0)>2*D:
            raise ValueError(('line cap',x,y))
    print('PASS',n,e,len(p),'sites',total,flush=True)


if __name__=='__main__':
    for n in expected:
        ray(n)
