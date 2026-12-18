"""A quadratic test for repeated displacements. All operations in Q(w)."""
from math import factorial
from itertools import pairwise
from field import K,Z,U,A,B,g,E,F,H,W,floor_n
from witness import cut,area

PRICES=[
    [1334,0,999,0,713,0,-279,0,16,0,141,0,-125,0,20,0,65,0,-67,0,11,0,41,0,-47],
    [667,0,555,0,-253,0,141,0,-94,0,68,0,-52,0,41,0,-34,0,29,0,-25,0,22,0,-20],
    [246,62,236,158,-203,-168,117,40,-72,25,-16,-50,89,36,-62,-7,-5,9,23,-39,-6,45,-3,-20,6],
    [246,136,454,248,38,210,168,59,-29,-66,-18,48,83,20,-47,-43,-22,12,37,28,-6,-31,-12,9,11],
    [177,-271,210,26,24,-67,29,12,-5,4,-18,26,-3,-33,21,8,-8,5,-4,1,-3,-2,12,-6,-3],
    [315,159,-18,40,9,-39,-18,23,23,-4,-15,-4,8,8,-3,-9,-3,6,5,-2,-5,-1,4,3,-1]]
R={(1,0):U};S={(0,1):U};ONE={(0,0):U}

def mul(p,q):
    out={}
    for (i,j),a in p.items():
        for (k,l),b in q.items():
            v=(i+k,j+l)
            out[v]=out.get(v,Z)+a*b
    return {z:w for z,w in out.items() if w!=0}

def add(*terms):
    out={}
    for p,t in terms:
        for z,c in p.items():
            out[z]=out.get(z,Z)+c*t
    return {z:w for z,w in out.items() if w!=0}

def price(i,v,l,r):
    x=add((v,2/(r-l)),(ONE,-(r+l)/(r-l)))
    pol=[ONE,x]
    for k in range(2,len(PRICES[i])):
        pol.append(add((mul(x,pol[-1]),K(2*k-1)/k),(pol[-2],K(1-k)/k)))
    return add(*[(p,K(t)/100) for p,t in zip(pol,PRICES[i])])

def integral(v,p):
    # Formal power series for signed triangles with one vertex at zero.
    D=max(sum(t) for t in p)
    out=Z
    for (x,y),(u,w) in zip(v,v[1:]+v[:1]):
        det=x*w-y*u
        if det==0:continue
        H0={}
        for a,b in [(x,y),(u,w)]:
            for d in range(D+1):
                for j in range(d+1):
                    i=d-j
                    H0[i,j]=H0.get((i,j),U if not d else Z)
                    if i:H0[i,j]+=a*H0[i-1,j]
                    if j:H0[i,j]+=b*H0[i,j-1]
        for (i,j),c in p.items():
            out+=det*c*H0[i,j]*factorial(i)*factorial(j)/factorial(i+j+2)
    return out

def tent(v,p):
    # Subtract one quarter of each of the four reflected prices.
    # Tent height 10.54. Each multiplier is 10.54/10/4=527/2000.
    pieces=[(v,p)]
    d,e,f=K(7)/10,K(3)/4,K(4)/5
    for i,j in [(2,1),(2,-1),(1,2),(1,-2)]:
        plus=[]
        x,y=K(i)/2,K(j)/2
        T=add((R,x),(S,y))
        for cell,base in pieces:
            for l,r,coef,shift in [
                    (-K(2),-f,0,0),(-f,-e,200,160),(-e,-d,-200,-140),
                    (-d,d,0,0),(d,e,200,-140),(e,f,-200,160),(f,K(2),0,0)]:
                z=cut(cut(cell,x,y,r),-x,-y,-l)
                if area(z)>0:
                    plus.append((z,add((base,1),(T,-K(coef)*527/2000),(ONE,-K(shift)*527/2000))))
        pieces=plus
    assert sum((area(t) for t,_ in pieces),Z)==area(v)
    return pieces

def regions():
    s=add((R,1),(S,1));d=add((R,1),(S,-1))
    mid=((A,A),(B,A),(B,B),(A,B))
    mid=cut(cut(mid,1,1,E),-1,-1,-F)
    p=add((price(0,R,A,B),1),(price(0,S,A,B),1),(price(1,s,F,E),1))
    yield 1,mid,p
    outer=((B,Z),(U,Z),(U,A),(B,A))
    outer=cut(cut(outer,1,-1,F),-1,1,-H)
    m=add((price(2,R,B,U),1),(price(3,S,Z,A),1),(price(4,d,H,F),1))
    for i,l,r in [(4,H,F),(5,E,W)]:
        v=cut(cut(outer,1,1,r),-1,-1,-l)
        yield 2,v,add((m,1),(price(i,s,l,r),1))

def main():
    size=lambda z:floor_n(z,10**9)
    mass=sum((4*y[0]*l/100 for y,l in zip(PRICES,(2*g,g,A,A,F-H,W-E))),Z)
    target=mass-K(527)/250
    cost=Z
    for c,v,p in regions():
        assert area(v)==integral(v,ONE)>0
        pieces=tent(v,p)
        here=c*sum((integral(t,mul(u,u)) for t,u in pieces),Z)
        print('pieces',len(pieces),'multiplicity',c,'square integral floor',size(here),flush=True)
        cost+=here
    value=2*target-cost
    print('floors at 1e9',size(mass),size(target),size(cost),size(value))
    assert value*10**9>24118657014 and value*10000>241186
    print('PASS strict displacement energy above 24.1186')
if __name__=='__main__':main()
