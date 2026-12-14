"""Construct and test diagonal hyperbola lifts by exact direction comparison."""
from math import gcd, isqrt
from argparse import ArgumentParser
from pathlib import Path


def prime(p):
    return p>=3 and p%2==1 and all(p%d for d in range(3,isqrt(p)+1,2))


def build(p,e,k=1):
    if not (prime(p) and e in (0,1) and k%p):
        raise ValueError("odd prime, colour 0 or 1 and nonzero parameter required")
    half = (p+1)//2
    for u in range(1,p):
        v = k*pow(u,-1,p)%p
        x,y = ((u+v)*half)%p,((u-v)*half)%p
        for i in (x,x+p):
            yield (i,y if (i+y)%2==e else y+p)


def independent(p,e,k,points):
    if len(set(points))!=len(points) or len(points)!=2*p-2:
        raise ValueError('count')
    for i,(a,b) in enumerate(points):
        if not (0<=a<2*p and 0<=b<2*p and (a+b)%2==e and (a*a-b*b-k)%p==0):
            raise ValueError('invalid site')
        seen = {}
        for c,d in points[i+1:]:
            u,v = c-a,d-b
            g = gcd(u,v)
            if (u,v)<(0,0):
                g = -g
            key = (u//g,v//g)
            if key in seen:
                raise ValueError('collinear', (a,b), seen[key], (c,d))
            seen[key] = (c,d)
    return len(points)*(len(points)-1)//2


def run(p,e,k):
    pts = list(build(p,e,k))
    pairs = independent(p,e,k,pts)
    if p<=37:
        brute = {(x,y) for x in range(2*p) for y in range(2*p)
                 if (x+y)%2==e and (x*x-y*y-k)%p==0}
        if brute!=set(pts):
            raise ValueError('missing lift')
    return pts,pairs


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--prime',type=int)
    parser.add_argument('--colour',type=int,choices=(0,1),default=0)
    parser.add_argument('--parameter',type=int,default=1)
    parser.add_argument('--out',type=Path)
    a = parser.parse_args()
    if a.prime is None:
        count = pairs = 0
        for p in range(3,102,2):
            if prime(p):
                for e in (0,1):
                    for k in range(1,p):
                        count += 1
                        pairs += run(p,e,k)[1]
        print('PASS',count,'sets and',pairs,'pairs, all odd primes through 101')
    else:
        pts,m = run(a.prime,a.colour,a.parameter)
        print('PASS',len(pts),'points and',m,'pairs')
        if a.out:
            a.out.write_bytes(('x,y\n'+''.join(f'{x},{y}\n' for x,y in pts)).encode())
