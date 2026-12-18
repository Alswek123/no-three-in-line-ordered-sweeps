"""Second exact calculation by pairwise products and boundary primitives.

Uses field.py for the ordered cubic field and only the six rows of
coefficients from energy.py. No cut routine or monomial integration is reused.
"""
from itertools import combinations, combinations_with_replacement
from functools import lru_cache
from math import comb
from field import K,U,Z,g
from energy import PRICES
s=U/2-g
r=1-s
c=1-g/2
d=1+g/2
m=(s*(1+r)+g)/(1-g)
u=m-(1-g)/2
v=m+(1-g)/2
X=(1,0);Y=(0,1);T=(1,1);D=(1,-1)

def region(*tests):
    """All pair intersections of active lines, followed by the convex hull."""
    inequalities=[]
    for (a,b),x,y in tests:
        inequalities.extend([(a,b,y),(-a,-b,-x)])
    pts=set()
    for (a,b,f),(i,j,h) in combinations(inequalities,2):
        k=a*j-b*i
        if k==0:continue
        x=(j*f-b*h)/k
        y=(a*h-i*f)/k
        if all(A*x+B*y<=C for A,B,C in inequalities):pts.add((x,y))
    def chain(p):
        H=[]
        for x,y in p:
            while len(H)>=2:
                (a,b),(c,d)=H[-2:]
                if (c-a)*(y-b)>(x-a)*(d-b):break
                H.pop()
            H.append((x,y))
        return H[:-1]
    P=sorted(pts)
    H=chain(P)+chain(reversed(P))
    return tuple(H) if len(H)>=3 else ()

def coeff(line):
    # Legendre coefficients to the even/odd power expansion by Rodrigues' formula.
    P=[Z]*25
    for n,w0 in enumerate(line):
        for i in range(1+n//2):
            P[n-2*i]+=K(w0*(-1)**i*comb(n,i)*comb(2*n-2*i,n))/(100*2**n)
    return tuple(P)

def conv(x,y):
    z=[Z]*(len(x)+len(y)-1)
    for i,a in enumerate(x):
        if a!=0:
            for j,b in enumerate(y):
                z[i+j]+=a*b
    return tuple(z)

def affine(form,l,h):
    return (2*form[0]/(h-l),2*form[1]/(h-l),-(h+l)/(h-l))

def F(a,x):return a[0]*x[0]+a[1]*x[1]+a[2]

@lru_cache(None)
def eval_edge(poly,x,y):
    # Ordinary polynomial expansion along a parametrized edge.
    z=[poly[-1]]
    for t in reversed(poly[:-1]):
        w=list(conv(z,(x,y-x)))
        w[0]+=t
        z=w
    return tuple(z)

def entry(P,Q,H):
    if not H:return Z
    (A,X1),(B,Y1)=P,Q
    J=A[0]*B[1]-B[0]*A[1]
    if J==0:
        assert A==B
        X1=conv(X1,Y1);Y1=(U,)
        B=(-A[1],A[0],Z)
        J=A[0]*A[0]+A[1]*A[1]
    R=(Z,)+tuple(z/(i+1) for i,z in enumerate(X1))
    out=Z
    for x,y in zip(H,H[1:]+H[:1]):
        u,w=F(B,x),F(B,y)
        if u==w:continue
        f=eval_edge(R,F(A,x),F(A,y))
        t=eval_edge(Y1,u,w)
        out+=(w-u)*sum((z/(i+1) for i,z in enumerate(conv(f,t))),Z)
    return out/J

def pieces():
    ends=[(s,r),(c,d),(r,U),(Z,s),(u,c),(d,v)]
    def data(i,form):
        x,y=ends[i]
        return (affine(form,x,y),coeff(PRICES[i])),((form,x,y),)
    yield 1,[data(0,X),data(0,Y),data(1,T)]
    for k in (4,5):
        yield 2,[data(2,X),data(3,Y),data(4,D),data(k,T)]

def tab():
    # 2|t| in [7/5,3/2] or [3/2,8/5]. Price for one chart is -psi/4.
    for normal in [(2,1),(2,-1),(1,2),(1,-2)]:
        for i in (1,-1):
            f=tuple(i*a for a in normal)
            for l,h,p in [(K(7)/5,K(3)/2,(Z,-K(527)/200)),
                          (K(3)/2,K(8)/5,(-K(527)/200,K(527)/200))]:
                a,b=f
                A=(a/(h-l),b/(h-l),-l/(h-l))
                yield (A,p),((f,l,h),)

def main():
    total=cost=Z;raw=list(tab())
    for (factor,L),want in zip(pieces(),[9850480321,5169796074,9041946366]):
        base=tuple(x for row,y in L for x in y)
        Q=L+raw
        here=Z
        for i,j in combinations_with_replacement(range(len(Q)),2):
            (f,t),(z,t1)=Q[i],Q[j]
            G=region(*(base+t+t1))
            here+=entry(f,z,G)*(1 if i==j else 2)
        here*=factor
        assert want<=here*10**9<want+1
        cost+=here
        print('PASS independent integral',want)
    for row,h in zip(PRICES,(r-s,d-c,1-r,s,c-u,v-d)):
        p=coeff(row)
        total+=4*h*sum((x/(i+1) for i,x in enumerate(p) if not i%2),Z)
    V=2*(total-K(527)/250)-cost
    assert 24118657014<V*10**9<24118657015
    assert (V-24)*17>2
    print('PASS independent energy and the 17 m criterion')
if __name__=='__main__':main()
