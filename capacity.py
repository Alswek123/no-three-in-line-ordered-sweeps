"""Exact mass, symmetry and directional capacity checks. Python 3.9+ standard library."""
import sys
from pathlib import Path
from fractions import Fraction as Q
from math import gcd
from hashlib import sha256

def read(path):
    data=Path(path).read_bytes()
    values=list(map(int,data.split()))
    k=values[0]
    if not 1<=k<=128 or len(values)!=1+k*k+(k+1)**2:
        raise ValueError("invalid dimensions")
    h=[values[1+i*k:1+(i+1)*k] for i in range(k)]
    t=[values[1+k*k+i*(k+1):1+k*k+(i+1)*(k+1)] for i in range(k+1)]
    for i in range(k+1):
        for j in range(k+1):
            if abs(t[i][j])>3000000 or t[i][j]!=t[j][i]:
                raise ValueError("clock or symmetry")
            if i==k or j==k:continue
            if not 0<=h[i][j]<=800000 or h[i][j]!=h[j][i]:
                raise ValueError("height or symmetry")
            if t[i][j]==t[i+1][j+1] and t[i][j] in (t[i][j+1],t[i+1][j]):
                raise ValueError("constant clock triangle")
    return k,h,t

def check(path):
    k,h,t=read(path)
    print("sha256",sha256(Path(path).read_bytes()).hexdigest())
    scale=100000
    mass=Q(sum(map(sum,h)),k*k*scale)
    peaks=[]
    print("k",k,"mass",mass,"approx",float(mass))
    for b in range(1,5):
        best=(Q(0),())
        for a in range(-b,b+1):
            if gcd(a,b)!=1:continue
            if a==0:
                # Take the full strip along the major coordinate.
                for i in range(k):
                    best=max(best,(Q(sum(h[i]),k*scale),(b,a,i)))
                continue
            step=abs(a)
            for c in range(min(0,-k*a)+1,k*b+max(0,-k*a)):
                s=0
                for u in range(step*k):
                    j=(a*(2*u+1)+2*step*c)//(2*b*step)
                    if 0<=j<k:s+=h[u//step][j]
                best=max(best,(Q(s,k*scale*b*step),(b,a,c)))
        print("height",b,"maximum",*best)
        peaks.append(best[0])
    tail=Q(max(map(max,h)),scale*5)
    print("tail from height 5 <=",tail)
    maximum=max(*peaks,tail)
    if maximum>=2:raise ValueError("not strictly below 2")
    print("PASS line capacity <=",maximum)
    return mass,maximum

if __name__=='__main__':
    check(sys.argv[1])
