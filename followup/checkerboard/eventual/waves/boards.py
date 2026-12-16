"""Exact upper and lower tests for the odd-board crossing examples.
No third-party packages needed. Uses calc.py for the small price problem.
"""
from fractions import Fraction as Q
from itertools import product
from math import gcd
from pathlib import Path

def require(test,label):
    if not test:
        raise ArithmeticError(label)


def dual(n,e):
    from calc import allowed, dot, size, solve, table
    value,x,_,_ = solve(n,e)
    m = (n-1)//2
    require(n%2 == 1,'odd side')
    def price(axial,j):
        i = 2 if axial else 0
        t = table(size(n,e),i,1-2*((m+j)%2))
        k = 2*j if axial else j
        def component(option):
            c,b,a = t[option]
            return dot(c+k*b+(k*k)*a,x)
        return max(component(opt) for opt in allowed(n,i,k))
    H = {j:price(True,j) for j in range(m+1)}
    D = {j:price(False,j) for j in range(e,n,2)}
    require(all(x >= 0 for x in (*H.values(),*D.values())),'negative')
    cost = 4*sum((2 if j else 1)*v for rows in (H,D) for j,v in rows.items())
    require(cost==value,'invoice')
    require(all(H[i]+H[j]+D[i+j]+D[i-j] >= 1 for i in H for j in range(i+1)
                if (i+j)%2==e),'uncovered')
    return value,H,D


def orbit(i,j):
    return sorted({(x*s,y*t) for x,y in ((i,j),(j,i))
                   for s,t in product((1,-1),repeat=2)})


def extras(n,k):
    # A line of primitive normal (a,b) with a >= b >= 0 has at most
    # 1+floor((n-1)/(a*stride)) sites. For at most 2k, the site cap suffices.
    for a in range(2,1+(n-1)//(2*k)):
        for b in range(1,a):
            if gcd(a,b)==1 and a*(1+((a+b)%2))*2*k <= n-1:
                yield a,b


def check_packing(n,e,k,d,weights,value):
    require(k>0 and d>0,'scales')
    P=[]
    for (i,j),v in weights.items():
        require(0<=j<=i and 2*i<n and (i+j)%2==e and 0<v<=d,'sites')
        P.extend((x,y,v) for x,y in orbit(i,j))
    require(len(set((x,y) for x,y,v in P))==len(P),'overlap')
    require(Q(sum(v for x,y,v in P),k*d)==value,'objective')
    count=0
    for a,b in [(1,0),(1,1),*extras(n,k)]:
        loads={}
        for x,y,v in P:
            c = a*x+b*y
            loads[c]=loads.get(c,0)+v
        require(max(loads.values())<=2*k*d,'line cap')
        count+=1
    return len(P),count


def write(n,e,k,d,weights,p):
    rows=[f'{n} {e} {k} {d}']
    for (x,y),mass in sorted(weights.items()):
        entry = '*' if mass==d else str(mass)
        rows.append(f'{x} {y} {entry}')
    p.write_bytes(('\n'.join(rows)+'\n').encode())


def check(n,e):
    p = Path(__file__).with_name(f'board{n}.txt')
    rows = p.read_text(encoding='ascii').splitlines()
    N,E,k,d = map(int,rows.pop(0).split())
    require((N,E)==(n,e),'header')
    weights={}
    for line in rows:
        i,j,q = line.split()
        weights[int(i),int(j)]=d if q=='*' else int(q)
    require(len(weights)==len(rows),'lines')
    value,H,D = dual(n,e)
    count,tests = check_packing(n,e,k,d,weights,value)
    return value,k,count,tests
