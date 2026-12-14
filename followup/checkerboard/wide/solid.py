"""A bounded, piecewise affine density reaching the checkerboard optimum.

The central part has eleven rational orbit weights. This program projects
the full expanded table, without using a spherical or segment component.
Python 3.10+ standard library. For the mathematics see solid.md.
"""
from collections import defaultdict
from math import gcd
from pathlib import Path
from sweep import triangle, peak, EMPTY, Z, K, p, m, h, constants, read, require
from check import alpha, g
from universal import box, lin, ceil, Q

# First vertex is marked. Coordinates shown here are twice R and twice S.
# The first column gives orbit mass in units of 1/114.
MIDDLE = [
    (12,(-2,1),(-2,2),(-1,1)),
    ( 8,(-2,1),(-1,0),(-1,1)),
    (26,(-2,2),(-2,1),(-1,1)),
    (16,(-1,0),(-2,1),(-1,1)),
    (17,(-1,0),(-1,1),(0,0)),
    (14,(-1,0),(0,-1),(0,0)),
    ( 4,(-1,1),(-2,1),(-2,2)),
    ( 6,(-1,1),(-2,1),(-1,0)),
    ( 7,(-1,1),(-1,0),(0,0)),
    ( 1,(0,0),(-1,0),(-1,1)),
    ( 3,(0,0),(-1,0),(0,-1)),
]


def middle():
    for w,a,b,c in MIDDLE:
        orbit = set()
        for sign in (-1,1):
            for flip in (False,True):
                pts = [tuple(sign*i for i in (v[::-1] if flip else v)) for v in (a,b,c)]
                orbit.add((pts[0],*sorted(pts[1:])))
        for tri in sorted(orbit):
            yield tuple((K(i)/2,K(j)/2) for i,j in tri),K(w)/(114*len(orbit))


def pieces():
    tris, weights = read(Path(__file__).with_name('wide.txt'),expected=133)
    for tri,w in zip(tris,weights):
        yield [(p+m*x,m*y) for x,y in tri],m*w
    local = list(middle())
    require(len(local)==42 and sum(w for tri,w in local)==1,'middle orbits')
    for tri,w in local:
        yield [((1+p)/2+h*r,(1-p)/2-h*s) for r,s in tri],h*w


def expand():
    for tri,w in pieces():
        # Coordinates centred at (1/2,1/2). All eight copies count.
        for flip in (False,True):
            for i in (-1,1):
                for j in (-1,1):
                    xy = [((x+y-1)*i/2,(x-y-1)*j/2) for x,y in tri]
                    yield tuple(t[::-1] if flip else t for t in xy),w/2


def profiles(table,a,b):
    events = defaultdict(lambda: EMPTY)
    for tri,w in table:
        knots = [a*x+b*y for x,y in tri]
        triangle(events,knots,w)
    return events


def upper(z,scale=10**9):
    lo,hi = 0,scale
    require(z>=0,'negative value')
    while z*scale > hi:
        hi *= 2
    while hi-lo>1:
        m0 = (hi+lo)//2
        if z*scale <= m0:
            hi = m0
        else:
            lo = m0
    return hi


def setup():
    constants()
    table = list(expand())
    require(len(table)==1400 and sum(w for tri,w in table)==alpha,'mass')
    bound = Z
    for tri,w in table:
        (x,y),(r,s),(t,v) = tri
        det = (r-x)*(v-y)-(t-x)*(s-y)
        require(w>0 and det!=0,'degenerate or sign')
        require(all(-1<=2*i<=1 and -1<=2*j<=1 for i,j in tri),'support')
        # Corner neighbourhoods are unused.
        require(all(2*(i*u+j*v0)<=2-p for u,v0 in tri for i in (-1,1)
                    for j in (-1,1)),'corner')
        bound += 6*w/max(det,-det)
    print('PASS',len(table),'positive triangles, total mass alpha, density <=',upper(bound,1),flush=True)
    return table


def basic(table):
    # All axial data outside the two active strips have uniform slack.
    events = profiles(table,1,0)
    require(peak(events)[0]==2,'full axial peak')
    r = (1-g)/2
    events[r] = events[r]
    events[-r] = events[-r]
    a,b,c = EMPTY
    last = None
    mid = Z
    for t,(A,B,C) in sorted(events.items()):
        if last is not None:
            if t<=-r or last>=r:
                require((a,b,c)==(Z,Z,2),'axial plateau')
            else:
                mid = max(mid,(a*last+b)*last+c,(a*t+b)*t+c)
                if a<0 and 2*a*last+b>0 and 2*a*t+b<0:
                    mid = max(mid,c-b*b/(4*a))
        a,b,c = a+A,b+B,c+C
        last = t
    require(min(events)==-K(1)/2 and max(events)==K(1)/2,'axial extent')
    require(mid<2,'central slack')
    require(peak(profiles(table,1,1))[0]==1,'diagonal peak')
    print('PASS axial outer density 2, central <=',upper(mid),'/ 10^9, diagonal peak 1',flush=True)


def tail(table,n=96):
    # Enclose a complete continuum of normal directions (1,t), 0<=t<=1.
    boxes = [(ceil(3*box(w)[1],1),[(box(x),box(y)) for x,y in tri]) for tri,w in table]
    tops = []
    for j in range(n):
        actions = []
        for wt,pts in boxes:
            knots = [[lin(n,x,k,y,n) for x,y in pts] for k in (j,j+1)]
            low = [min(u[0],v[0]) for u,v in zip(*knots)]
            high = [max(u[1],v[1]) for u,v in zip(*knots)]
            span = max(low)-min(high)
            require(span>0,'increase angular resolution')
            value = ceil(wt*Q,span)
            actions.append((min(low),value))
            actions.append((max(high),-value))
        count = top = 0
        for key,delta in sorted(actions,key=lambda x:(x[0],-x[1])):
            count += delta
            top = max(top,count)
        require(count==0,'incomplete interval scan')
        tops.append(top)
    print('PASS',n,'angle bins, normalized projection density <=',max(tops),'/',Q,flush=True)
    return max(tops)


def extra(table,threshold):
    wc = 0
    checks = spans = 0
    for a in range(2,threshold):
        for b in range(1,a):
            cap = 1+(a+b)%2
            if gcd(a,b)!=1 or a*cap>=threshold:
                continue
            top,n = peak(profiles(table,a,b))
            require(top>0 and top<cap,('extra cap',a,b,upper(top)))
            wc = max(wc,upper(top/cap))
            checks += 1
            spans += n
            print(a,b,n,upper(top/cap),flush=True)
    print('PASS',checks,'directions,',spans,'spans, worst cap fraction <=',wc,'/ 10^9',flush=True)
    return wc


if __name__=='__main__':
    table = setup()
    basic(table)
    edge = tail(table)
    require(edge<16*Q,'tail slack')
    require(extra(table,16)<10**9,'finite slack')
