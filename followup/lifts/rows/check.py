"""Exact checks for Rows.pdf. Python 3.10+ with assertions enabled."""
from pathlib import Path
import csv
import math

if not __debug__:
    raise RuntimeError("remove -O and run again")

from fractions import Fraction
from itertools import combinations, permutations, product
from collections import Counter

def lines(y):
    """Maximal nontrivial lines, using zero-based indices."""
    out=set()
    for i,j in combinations(range(len(y)),2):
        L=tuple(k for k in range(len(y))
                if (j-i)*(y[k]-y[i])==(k-i)*(y[j]-y[i]))
        if len(L)>=3:
            out.add(L)
    return sorted(out)

def integral(n,T):
    for k in range(n,-1,-1):
        for w in combinations(range(n),k):
            if all(sum(i in w for i in t)<=2 for t in T):
                return w
    raise AssertionError

def lower(n,T,k,d):
    # Find y_i in {0,1/d,...,1}, sum k/d, line sums at most two.
    A=[[] for i in range(n)]
    for j,t in enumerate(T):
        for i in t:
            A[i].append(j)
    cap=[2*d]*len(T)
    order=sorted(range(n),key=lambda i:-len(A[i]))
    w=[0]*n
    def rec(pos,rem):
        if rem==0:
            return w[:]
        if pos==n or d*(n-pos)<rem:
            return None
        i=order[pos]
        mx=min([d,rem]+[cap[j] for j in A[i]])
        for b in range(mx,max(-1,rem-(n-1-pos)*d-1),-1):
            for j in A[i]:
                cap[j]-=b
            w[i]=b
            sol=rec(pos+1,rem-b)
            if sol is not None:
                return sol
            for j in A[i]:
                cap[j]+=b
        w[i]=0
        return None
    return rec(0,k)

def pair_bounds(y):
    """Verify a lower and upper bound with matching integer-scaled values."""
    n=len(y)
    T=lines(y)
    w=integral(n,T)
    for d in (1,2,3,6):
        best=n*d+1
        heavy=None
        for L in product(range(d+1),repeat=len(T)):
            cost=2*sum(L)
            if cost>=best:
                continue
            need=[d]*n
            for g,ell in zip(L,T):
                if g:
                    for i in ell:
                        need[i]-=g
            cost+=sum(max(0,r) for r in need)
            if cost<best:
                best=cost
                heavy=L
                if cost==len(w)*d:
                    break
        assert best>=len(w)*d
        if best==len(w)*d:
            z=[int(i in w)*d for i in range(n)]
        else:
            if d==1:
                continue
            z=lower(n,T,best,d)
            if z is None:
                continue
        extra=[max(0,d-sum(g for g,t in zip(heavy,T) if i in t)) for i in range(n)]
        assert all(g>=0 for g in heavy+tuple(extra))
        assert 2*sum(heavy)+sum(extra)==sum(z)==best
        for i in range(n):
            assert extra[i]+sum(g for g,t in zip(heavy,T) if i in t)>=d
        assert all(0<=v<=d for v in z)
        assert all(sum(z[i] for i in t)<=2*d for t in T)
        return len(w),Fraction(best,d),w,z,heavy,extra,d
    raise AssertionError(y)

def text_tables():
    """Check the numerical LaTeX rows, apart from visual formatting."""
    doc=(Path(__file__).resolve().parent/'Rows.tex').read_text(encoding='utf8')
    def rows(title):
        part=doc.split(title,1)[1].split(r'\end{tabular}',1)[0]
        part=part.split(r'\hline',1)[1]
        return [s.strip().replace('$','').split('&') for s in part.strip().split(r'\\') if s.strip()]
    a=rows("The first nonzero differences")
    b=rows("Reconstructing the two certificates")
    assert len(a)==9 and len(b)==6
    for t in b:
        assert len(t)==10
    pairs={}
    for t in b:
        for j in (0,5):
            i,z,h,c,d=map(int,t[j:j+5])
            assert i not in pairs and c+d!=0
            pairs[i]=(z,h,c,d)
    assert set(pairs)==set(range(12))
    return [list(map(int,s)) for s in a],pairs

def small():
    printed,_=text_tables()
    total=0
    for n in range(1,10):
        c=Counter()
        examples=[]
        for a in permutations(range(0,n,2)):
            for b in permutations(range(1,n,2)):
                y=[0]*n
                y[::2]=a
                y[1::2]=b
                m,z,*_=pair_bounds(y)
                c[z-m]+=1
                if z-m>=1:
                    examples.append(y)
        print(n,sum(c.values())," ".join(str(k)+"="+str(c[k]) for k in sorted(c)))
        total+=sum(c.values())
        if n==7:
            assert max(c)>0
        assert n==9 or max(c)<1
        assert n>6 or max(c)==0
    assert total==3656
    target=[0,7,4,1,6,3,2,5,8]
    assert len(examples)==4 and target in examples
    print('full point examples', sorted(examples))
    print('witness',target,lines(target),pair_bounds(target))

def large():
    with (Path(__file__).resolve().parent/'board.tsv').open(encoding='ascii') as f:
        data=list(csv.DictReader(f,delimiter='\t'))
    n=len(data)
    assert n==720 and [int(a['x']) for a in data]==list(range(n))
    Y=[int(a['y']) for a in data]
    assert sorted(Y)==list(range(n)) and all((i+v)%2==0 for i,v in enumerate(Y))
    cls=[a['class'] for a in data]
    take=[int(a['integer']) for a in data]
    wt=[int(a['twice_weight']) for a in data]
    assert all(u in (0,1) for u in take)
    assert all(z in (0,1,2) for z in wt)
    assert sum(take)==392 and sum(wt)==808
    assert Counter(cls)=={'core':108,'anchor':320,'other':292}
    # Count every line by its leftmost point. All x coordinates differ.
    # Keep every pair, including the lines of size two.
    large_lines=[]
    seen=0
    for i in range(n):
        rays={}
        for j in range(n):
            if i==j:
                continue
            x,y=j-i,Y[j]-Y[i]
            g=math.gcd(x,y)*(1 if i<j else -1)
            rays.setdefault((x//g,y//g),[]).append(j)
        for v,r in rays.items():
            if r[0]<i:
                continue
            L=[i]+r
            seen+=math.comb(len(L),2)
            assert sum(take[j] for j in L)<=2
            assert sum(wt[j] for j in L)<=4
            if len(L)>2:
                assert len(L)<=4
                large_lines.append(tuple(L))
    assert seen==math.comb(n,2)
    counts=Counter(map(len,large_lines))
    assert counts=={3:1924,4:231}
    triples={q for L in large_lines for q in combinations(L,3)}
    assert len(triples)==2848
    # Upper certificates for both objectives from the labels in the TSV.
    # These checks use a second description of the lines by determinants.
    y9=[0,7,4,1,6,3,2,5,8]
    m,f=pair_bounds(y9)[:2]
    assert (m,f)==(6,7)
    assert len(lines(y9))==6
    expected=set()
    dual=[0]*n
    def price_line(t,u):
        i,j=t[:2]
        assert i!=j
        line={k for k in range(n) if (j-i)*(Y[k]-Y[i])==(k-i)*(Y[j]-Y[i])}
        assert set(t)<=line
        for x in line:
            dual[x]+=u
        return 2*u
    cost=0
    covered=set()
    for j in range(12):
        block=sorted((int(a['index']),i) for i,a in enumerate(data)
                     if cls[i]=='core' and int(a['copy'])==j)
        assert [s for s,_ in block]==list(range(9))
        h=[i for _,i in block]
        assert covered.isdisjoint(h)
        covered.update(h)
        for q in lines(y9):
            assert len(q)==3
            t=tuple(sorted(h[i] for i in q))
            expected.add(t)
            assert t in triples
        for q in [(1,2,3),(1,5,6),(3,5,7),(6,7,8)]:
            cost+=price_line([h[i] for i in q],1)
        for i in (0,0,2,4,4,8):
            dual[h[i]]+=1
            cost+=1
    assert len(covered)==108
    assert {q for q in triples if all(cls[i]!='other' for i in q)}==expected
    C={2*s for s in range(-120,121) if s%3}
    assert len(C)==160
    assert Counter(sum(u-i==d for i,u in enumerate(Y)) for d in C)=={4:133,3:26,2:1}
    for d in C:
        H=[i for i in range(n) if Y[i]-i==d]
        assert len(H)>=2 and sum(cls[i]=='anchor' for i in H)==2
        assert covered.isdisjoint(H)
        covered.update(H)
        cost+=price_line(H,2)
    assert len(covered)==n
    assert min(dual)>=2 and cost==sum(wt)
    assert 12*m+2*len(C)==sum(take)
    print('720 sites, line sizes 3 and 4:', counts[3],counts[4], 'triples',len(triples))
    print('12 copies and 160 lines. Integer',sum(take),'LP',cost//2)


def local():
    # A finite check of the numerical slack used for dense matchings.
    t=4096
    assert 4*960**t*60*1000<math.factorial(t)
    assert 6**6<16*5**5
    assert 485*54==486*(54-Fraction(1,9))
    for a,b,c,d,e,f in product((84,102),repeat=6):
        w=300
        z=w//6
        v=(z,a-z,d-c+e-z,f-a+z,c-e+z,e-z)
        assert 20*min(v)>=w
        if a+b+c==d+e+f:
            assert (v[0]+v[1],v[2]+v[3],v[4]+v[5])==(a,b,c)
            assert (v[2]+v[4],v[0]+v[5],v[1]+v[3])==(d,e,f)
    # All count pairs in a 2+2 block.
    for p,q in product(range(3),repeat=2):
        assert 2-p-q+p*q>=2-max(p,q)
    # The sign identity for a forbidden row, and averaging over defects.
    for x,y,z in product((-1,1),repeat=3):
        for l,m,h in product((-1,1),repeat=3):
            X,Y,Z=(int(x==l),int(y==m),int(z==h))
            if x*y*z!=l*m*h:
                assert X*Y*Z==0
                assert 2-X-Y-Z==2*(1-X)*(1-Y)*(1-Z)
    # Exhaust all independent-set endpoint choices on a subdivided edge.
    for u,v in product(range(2),repeat=2):
        optimum=max(a+b for a,b in product(range(2),repeat=2)
                    if not (a*u or a*b or b*v))
        assert optimum==1-u*v
        assert u+v-u*v<=1
    print("local numerical and sign checks passed")

if __name__=='__main__':
    small()
    large()
    local()
