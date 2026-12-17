"""Exact checker for the 144-point board. Python 3.10+, no external packages.
Run without -O. See Cycles.pdf for the argument connecting the tests.
"""
from pathlib import Path
from itertools import combinations, combinations_with_replacement
from collections import Counter
import math

if not __debug__:
    raise RuntimeError('enable assertions')

# v, base coordinates, first vector, second vector, three edge IDs,
# three sign bits. The first clause line uses these bits (1 means negative).
ROWS=[
    [0,43,57,-2,2,-1,-1,2,1,0,1,1,0],
    [1,-100,12,2,-1,1,2,5,4,3,0,0,1],
    [2,64,56,6,-9,-1,-1,7,6,8,1,1,1],
    [3,-9,26,-18,-5,-6,7,0,10,9,1,1,1],
    [4,50,-2,-4,-3,4,-2,12,11,13,1,0,0],
    [5,16,-105,-3,1,-5,3,14,11,15,1,0,0],
    [6,-39,24,18,-9,-10,-4,1,14,3,1,1,1],
    [7,-93,-25,6,-5,16,13,9,16,15,0,1,0],
    [8,-58,45,-7,-4,2,3,17,4,12,1,0,0],
    [9,67,-48,-13,2,-1,-1,17,16,6,1,1,1],
    [10,18,91,-2,0,-3,3,5,7,10,1,1,1],
    [11,-37,-78,9,9,3,-4,13,8,2,0,0,1],
]

GRAPH = [[0,3],[0,6],[0,11],[1,6],[1,8],[1,10],[2,9],[2,10],[2,11],[3,7],[3,10],[4,5],[4,8],[4,11],[5,6],[5,7],[7,9],[8,9]]
TEMPLATE = [[0,0],[3,0],[6,0],[0,3],[0,6],[2,2],[1,1],[1,2],[5,1]]
STARS = [sum(1<<i for i,e in enumerate(GRAPH) if v in e) for v in range(12)]

def build(rows):
    points, literals, block, edges, signs = [], [], {}, [], {}
    def add(point,tag):
        points.append(point)
        literals.append(tag)
        return len(points)-1
    for row in sorted(rows):
        v,x,y,u,w,r,t,*rest=row
        start=len(points)
        assert start==9*v
        ids=rest[:3]
        b=rest[3:6]
        assert len(set(ids))==3 and sum(1<<i for i in ids)==STARS[v]
        assert sum(b)%2==int(v!=0)
        for a,c in TEMPLATE:
            add((2*(x+a*u+c*r),2*(y+a*w+c*t)),None)
        for j,k in enumerate([5,3,4]):
            e=ids[j]
            for i,d in [(j,b[j]),(k,1-b[j])]:
                lit=(e,1-2*d)
                literals[start+i]=lit
                signs[e,v,1-2*d]=start+i
            block[e,start+j,start+k]=start+6+j
            edges.append((start+j,start+k,start+6+j))
        for q in [(0,1,2),(0,3,4),(1,4,5),(2,3,5)]:
            edge=tuple(start+i for i in q)
            assert math.prod(literals[i][1] for i in edge)==(1 if v==0 else -1)
            assert set(literals[i][0] for i in edge)==set(ids)
            edges.append(edge)
    for e,(i,j) in enumerate(GRAPH):
        for a in (1,-1):
            p,q=signs[e,i,a], signs[e,j,-a]
            z=tuple((x+y)//2 for x,y in zip(points[p],points[q]))
            b=add(z,None)
            block[e,p,q]=b
            edges.append((p,q,b))
    pts=[(x+y,x-y) for x,y in points]
    c=min(x for x,y in pts)
    f=min(y for x,y in pts)
    pts=[(x-c,y-f) for x,y in pts]
    assert max(max(t) for t in pts)+1==485 and min(min(t) for t in pts)==0
    assert all((x+y)%2==0 for x,y in pts)
    return pts,literals,{tuple(sorted(t)) for t in edges},block

def triple(P,t):
    (x,y),(a,b),(r,s)=(P[i] for i in t)
    return (a-x)*(s-y)==(b-y)*(r-x)

def check(P,L,T,B):
    assert len(P)==len(set(P))==144
    assert len({(x+y)&1 for x,y in P})==1
    assert len(B)==72 and len(T)==120
    geometric={t for t in combinations(range(144),3) if triple(P,t)}
    assert geometric==T, (geometric-T,T-geometric)
    assert len({pair for t in T for pair in combinations(t,2)})==360
    U={i for i,a in enumerate(L) if a is None or a[1]==1}
    violations=[t for t in T if U.issuperset(t)]
    assert len(U)==108 and len(violations)==1 and max(violations[0])<6
    U.remove(min(violations[0]))
    assert len(U)==107 and all(not U.issuperset(t) for t in T)
    assert all(sorted(a[1] for a in L if a and a[0]==e)==[-1,-1,1,1] for e in range(18))
    assert set(B.values())=={i for i,a in enumerate(L) if a is None}
    assert { (i,min(p,q),max(p,q)) for i,p,q in B } == {
       (e,i,j) for i,j in combinations(range(144),2)
       for e in range(18) if L[i] and L[j] and L[i][0]==e and L[j][0]==e and L[i]!=L[j]}
    print("PASS board",max(max(t) for t in P)+1,"colour",sum(P[0])%2,"sites",len(P),
          "triples",len(T),"witness",len(U),"min squared distance",min((x-u)**2+(y-v)**2 for (x,y),(u,v) in combinations(P,2)))
    return U

def tables(P, L, T, B, U):
    blocker_slot={i:e for (e,p,q),i in B.items()}
    expected=['id\tx\ty\trole\tedge\tsign\ttwice_mass\tin_107']
    for i,(x,y) in enumerate(P):
        e,s=L[i] if L[i] else (blocker_slot[i],0)
        expected.append('\t'.join(map(str,[i,x,y,'literal' if s else 'blocker',
                                            e,s,1 if s else 2,int(i in U)])))
    here=Path(__file__).resolve().parent
    assert expected==(here/'points.tsv').read_text('utf8').splitlines()
    lines=['p\tq\tr\ttype']
    for t in sorted(T):
        kind='clause' if all(L[i] for i in t) else 'link'
        lines.append('\t'.join(map(str,[*t,kind])))
    assert lines==(here/'triples.tsv').read_text('utf8').splitlines()
    assert sum(1 if a else 2 for a in L)==216
    assert all(sum(1 if L[i] else 2 for i in t)<=4 for t in T)
    counts=Counter(sum(set(t)<=U|{i} for t in T) for i in range(144) if i not in U)
    assert sum(counts.values())==37 and min(counts)>0
    print('PASS two tables and half-weights. Conflicts on one addition',sorted(counts.items()))

def integer_blocks():
    hist=Counter()
    for mask in range(256):
        x=[(mask>>i)&1 for i in range(8)]
        if not all(x[i]+x[2+j]+x[4+2*i+j]<=2 for i in range(2) for j in range(2)):
            continue
        hist[sum(x)]+=1
        if sum(x)>=6:
            assert x[4:]==[1]*4 and x[:4] in ([1,1,0,0],[0,0,1,1])
    assert hist[6]==2 and max(hist)==6
    print('PASS single block',sorted(hist.items()))

def masks(n, d):
    return [sum(1<<i for i in S) for size in range(d+1)
            for S in combinations(range(n),size)]

def verify_psd(A):
    """Exact symmetric elimination. The common positive gcd is immaterial."""
    n=len(A)
    assert all(A[i][j]==A[j][i] for i in range(n) for j in range(i))
    rank=0
    for i in range(n):
        row=A[i]
        p=row[i]
        if p==0:
            assert not any(row[i:])
            continue
        assert p>0
        rank+=1
        # All intermediate pivots here are small but avoid growth in general.
        g=0
        for j in range(i+1,n):
            z=A[j]
            a=z[i]
            for k in range(i+1,n):
                z[k]=p*z[k]-a*row[k]
                g=math.gcd(g,z[k])
        if g>1:
            for j in range(i+1,n):
                for k in range(i+1,n):
                    A[j][k]//=g
    return rank

def parity():
    psi=[0]*(1<<18)
    cuts=Counter()
    lo=[99]*13
    for F in range(1<<12):
        size=F.bit_count()
        cut=0
        for v in range(12):
            if (F>>v)&1:
                cut^=STARS[v]
        a=cut.bit_count()
        lo[size]=min(lo[size],a)
        cuts[size,a]+=1
        if 3<=size<=9:
            assert a>=5
        if a<=4 and size<=2:
            assert psi[cut]==0
            psi[cut]=1-2*(F&1)
    assert cuts[12,0]==1 and cuts[0,0]==1
    assert sum(1 for s in psi if s)==31
    B=masks(18,2)
    R=verify_psd([[psi[x^y] for x in B] for y in B])
    assert R==100
    shifts=0
    for x in masks(18,4):
        for v,S in enumerate(STARS):
            if (x^S).bit_count()<=4:
                assert psi[x^S]==(-1 if v==0 else 1)*psi[x]
                shifts+=1
    assert shifts==9096
    print('PASS cut minima',lo,'sign moments',len(B),'rank',R,'shifts',shifts)
    return psi

def linear(L,T):
    # Positive rescalings of all the nonconstant primitive factors.
    # Constants, positive sums and zero need no separate test.
    A={(0,)}
    for e,s in [a for a in L if a is not None]:
        A.add((0,s*(1<<e)))
    for t in T:
        if any(L[i] is None for i in t):
            assert sum(1 for i in t if L[i] is None)==1
            a,b=[L[i] for i in t if L[i] is not None]
            assert a[0]==b[0] and a[1]!=b[1]
            continue
        S=tuple(sorted(-L[i][1]*(1<<L[i][0]) for i in t))
        A.add((0,)+S)
    assert len(A)==85
    return sorted(A,key=lambda a:(len(a),a))

def prod(A,B):
    C=Counter()
    for x in A:
        for y in B:
            C[abs(x)^abs(y)]+=(1 if (x<0)==(y<0) else -1)
    return tuple((u,v) for u,v in sorted(C.items()) if v)

def local(psi,A):
    I=masks(18,1)
    ranks=Counter()
    pairs={}
    for x,y in combinations_with_replacement(range(len(A)),2):
        pq=prod(A[x],A[y])
        def moment(z):
            return sum(v*psi[u^z] for u,v in pq)
        cache={z:moment(z) for z in masks(18,2)}
        r=verify_psd([[cache[u^v] for v in I] for u in I])
        ranks[r]+=1
        pairs[x,y]=pq
    assert len(pairs)==3655
    print("PASS degree-one squares",len(pairs),"localizers, ranks",sorted(ranks.items()))
    return pairs

def products(psi,A,pairs):
    # Split each sorted multiset into two pairs. All indices include
    # the constant, so shorter products are checked as well.
    n=len(A)
    scores=Counter()
    double=masks(18,2)
    tail=[ [pairs[x,y] for x in range(i,n) for y in range(x,n)] for i in range(n)]
    for (i,j),left in pairs.items():
        row={z:sum(v*psi[u^z] for u,v in left) for z in double}
        for right in tail[j]:
            val=sum(row[u]*v for u,v in right)
            assert val>=0
            scores[val]+=1
    assert sum(scores.values())==math.comb(88,4)
    print("PASS constant squares",sum(scores.values()),"products, raw scores",sorted(scores.items()))

def degree_five():
    # Twice a reader is the sign plus one. Check 4 times the average
    # loss and the lower bound on block deficit on all 16 states.
    for t in range(16):
        a,b,c,d=[(t>>i)&1 for i in range(4)]
        p,q=a+b,c+d
        total=sum(r*(2-p)+(1-r)*(2-q) for r in (a,b,1-c,1-d))
        assert total==8-2*(p+q)-(p-q)**2
        assert total<=5*(2-p-q+p*q)
    groups=[(0,3),(6,),(5,7),(1,10),(2,11),(9,),(4,8)]
    assert sorted(v for G in groups for v in G)==list(range(12))
    pref=0
    sign=1
    sizes=[]
    for i,G in enumerate(groups):
        union=cut=0
        for v in G:
            union|=STARS[v]
            cut^=STARS[v]
            if v==0:
                sign=-sign
        assert union.bit_count()<=5
        x,y,z=pref&~cut,pref&cut,cut&~pref
        assert x^y==pref and y^z==cut and x^z==pref^cut
        if 0<i<6:
            e=x&-x
            assert e and max(a.bit_count() for a in (x^e,y,z))<=2
            for u,w,h in ((x^e,y,pref^e),(y,z,cut),(x^e,z,pref^cut^e)):
                assert u^w==h
        pref^=cut
        assert pref.bit_count()<=5
        sizes.append((x.bit_count(),y.bit_count(),z.bit_count()))
    assert sizes==[(0,0,4),(3,1,2)]+[(3,2,2)]*3+[(3,2,1),(0,4,0)]
    assert pref==0 and sign==-1
    # The displayed decimal upper bound follows from pi>3.1415 and
    # sin(t)>=t-t^3/6 for t>=0. Protect its rounding with integers.
    m,n=31415,140000
    assert 28*1000*(6*m*n*n-m**3)**2 > 277*5*(6*n**3)**2
    print("PASS degree-five reader loss, groups and supports",sizes)

if __name__=="__main__":
    P,L,T,B=build(ROWS)
    U=check(P,L,T,B)
    tables(P,L,T,B,U)
    integer_blocks()
    psi=parity()
    A=linear(L,T)
    pairs=local(psi,A)
    products(psi,A,pairs)
    degree_five()
