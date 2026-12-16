"""Six rows on a torus. Explicit witnesses and a finite exhaustive line test."""
from itertools import product
from math import lcm

def need(x,msg):
    if not x:raise ArithmeticError(msg)

def crt(a,b,m,n):
    return (a+m*((b-a)*pow(m,-1,n)%n))%(m*n)

def witness(d):
    z3=(0,1,2)
    F2=(0,1)
    if d==1:return [(0,0),(1,0)]
    if d==2:return list(product(F2,repeat=2))
    if d==3:return [(1,0),(0,1),(2,0),(0,2)]
    if d==9:return [(x,b+3*(x*x%3)) for x,b in product(z3,F2)]
    def pt(a,b,x,y):
        return (crt(a,x,2,3),crt(b,y,d&-d,d//(d&-d)))
    if d==6:
        return [pt(i//2,i%2,u*h,v*h)
                for i,(u,v) in enumerate([(1,0),(0,1),(1,1),(1,-1)])
                for h in [-1,1]]
    if d==18:
        return ([pt(0,b,x,b+3*x*x) for b,x in product(F2,z3)]+
                [pt(1,0,x,2) for x in (-1,1)]+
                [pt(1,1,x,2+3*x) for x in (-1,1)])
    if d==36:
        return [pt(a,b+2*(x==0),x,b+3*(a*x if x else (-1)**a))
                for a,b,x in product(F2,F2,z3)]
    if d==54:
        return [pt(a,b,x,a+3*b+9*x*x) for a,b,x in product(F2,F2,z3)]
    raise ValueError(d)

def check_lines(m,n,S):
    L=lcm(m,n)
    need(len(set(S))==len(S),'repetition')
    need(all(0<=x<m and 0<=y<n for x,y in S),'representatives')
    # Every coset containing a point is tested using that point as origin.
    count=0
    for i in range(m):
        for j in range(n):
            H={(k*i%m,k*j%n) for k in range(L)}
            for x,y in S:
                seen=[p for p in S if ((p[0]-x)%m,(p[1]-y)%n) in H]
                need(len(seen)<=2,(i,j,seen))
                count+=1
    return count

def value(n):
    if n%3:
        return 4 if n%2==0 else 2
    if n%2:
        return 6 if n%9==0 else 4
    if n%9:return 8
    if n%4 and n%27:return 10
    return 12

def base(n):
    for d in (1,2,3,6,9,18,36,54):
        if n%d==0 and value(n)==value(d):return d
    raise ArithmeticError(n)

def check():
    print('Exact finite bases on Z/6 x Z/d')
    for d in (1,2,3,6,9,18,36,54):
        S=witness(d)
        need(len(S)==value(d),'count')
        count=check_lines(6,d,S)
        print('PASS',d,len(S),'tests',count,'sites',*sorted(S))
    for e in range(108):
        need(value(e+1)==value(e+109),'period')
        need(base(e+1)==base(e+109),'base')
    for d in range(1,108):
        need(any(value(n)!=value(n+d) for n in range(1,109)),('smaller period',d))
    print('PASS least period of the proposed table is 108')
    print('witness shifts',[(d,next(n for n in range(1,109) if value(n)!=value(n+d))) for d in (36,54)])
    print('This tests the lower-bound examples. See the proof for the universal upper bounds.')

if __name__=='__main__':check()
