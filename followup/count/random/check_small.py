"""Exact finite checks of the counting identities in Shuffle.pdf.
Python 3.10+, standard library only. These are regression tests, not
checks of the asymptotic error estimates, optimality or novelty.
"""
from itertools import combinations, permutations, product
from math import factorial, comb, prod, gcd
from fractions import Fraction as Q
from collections import defaultdict


def check(ok):
    if not ok:
        raise ArithmeticError("disagreement")


def line(a, b, c):
    return (a[0]-b[0])*(a[1]-c[1]) == (a[1]-b[1])*(a[0]-c[0])


def legal(T):
    return all(not line(a,b,c) for a,b,c in combinations(T,3))


def matching(T):
    return len(T) == len({a for a,_ in T}) == len({b for _,b in T})


def edges(n, d):
    for I in combinations(range(n), d):
        for J in permutations(range(n), d):
            yield frozenset(zip(I,J))


def fall(n,k):
    return prod(range(n-k+1,n+1)) if k<=n else 0


def case(n, par):
    m = 3
    cells = [(i,j) for i,j in product(range(n),repeat=2)
             if par is None or (i+j)%2 == par]
    # Deliberately nonuniform weights. No rational probabilities are rounded.
    h = {(i,j):1+(7*i*i+3*i*j+5*j*j+11*i+13*j)%17 for i,j in cells}
    value = lambda T: prod(h[x] for x in T)
    F = {frozenset(t) for t in combinations(cells,m) if matching(t) and legal(t)}
    check(F == {t for t in edges(n,m) if t <= h.keys() and legal(t)})
    w = {x:factorial(m)*value(x) for x in F}
    # Two ways to sum all ordered pairs, grouped by overlap k.
    z1, z2 = sum(w.values()), sum(w.values())**2
    allpairs = [0]*(m+1)
    compatible = [0]*(m+1)
    unionweights = [0]*(m+1)
    numbers = [0]*(m+1)
    for A in F:
        for C in F:
            U = A|C
            k = 2*m-len(U)
            q = w[A]*w[C]
            allpairs[k] += q
            unionweights[k] += value(U)
            numbers[k] += 1
            if matching(U):
                compatible[k] += q
    check(sum(allpairs)==z2)
    # First pick the common sites. A fixed sequence of the three
    # labels corresponds to independent orderings in its three slots.
    for k in range(m+1):
        f = factorial(k)*factorial(m-k)**2
        seq_weight = seq_count = 0
        for R in combinations(cells,k):
            S = frozenset(R)
            if not matching(S):
                continue
            Y = [t-S for t in F if S<=t]
            for i,B in enumerate(Y):
                for D in Y[:i+1]:
                    if B.isdisjoint(D):
                        a = f * (1 if B==D else 2)
                        seq_count += a
                        seq_weight += a*value(S)*value(B)*value(D)
        check(seq_count == numbers[k]*f)
        check(seq_weight == unionweights[k]*f)
        check(allpairs[k] <= comb(m,k)**2*factorial(k)*max(h.values())**k*seq_weight)
        check(f*comb(m,k)**2*factorial(k) == factorial(m)**2)
    # Compare the first two moments in actual uniform partial matchings
    # against the falling-product formulas. The second moment uses only
    # compatible unions. The Bernoulli model uses all pairs.
    for d in range(m,n+1):
        total = count1 = count2 = 0
        for P in edges(n,d):
            z = sum(w.get(frozenset(t),0) for t in combinations(P,m))
            total += 1
            count1 += z
            count2 += z*z
        def prob(i):
            return Q(fall(d,i),fall(n,i)**2) if i<=d else Q(0)
        check(total==comb(n,d)*fall(n,d))
        check(Q(count1,total)==prob(m)*z1)
        check(Q(count2,total)==sum(u*prob(2*m-k) for k,u in enumerate(compatible)))
    if n==4 and par is None:
        vals = defaultdict(int)
        for x in F:
            vals[sum(1<<(n*i+j) for i,j in x)]=w[x]
        Z = [0]*(1<<(n*n))
        for u,v in vals.items():
            Z[u]=v
        for i in range(n*n):
            for u in range(len(Z)):
                if u & (1<<i):
                    Z[u]+=Z[u^(1<<i)]
        # All 2^16 Bernoulli supports with p=1/2.
        check(sum(Z)==z1*2**(n*n-m))
        check(sum(v*v for v in Z)==sum(u*2**(n*n-2*m+k) for k,u in enumerate(allpairs)))
    print("n",n,"parity",par,"legal matchings",len(F),"pairs by overlap",numbers)


def multiplicity():
    # Build the actual conditional supports for all unordered prefixes
    # of unions of two legal three-edge matchings. The overlap is fixed
    # in the conditioning. A proposed next draw must extend both sets.
    F = [T for T in edges(4,3) if legal(T)]
    cont = defaultdict(set)
    for A in F:
        for C in F:
            atoms = frozenset((u,int(u in A)+2*int(u in C)) for u in A|C)
            for j in range(1,len(atoms)-1):
                for prefix in combinations(atoms,j):
                    P = frozenset(prefix)
                    cont[len(A&C),P].update(atoms-P)
    hist = [0,0,0]
    cells = list(product(range(4),repeat=2))
    same = {(x,y):frozenset(u for u in cells if u not in (x,y) and line(x,y,u))
            for x,y in permutations(cells,2)}
    for (_,P),options in cont.items():
        for (x,a),(y,b) in combinations(options,2):
            mask = a & b
            if x==y or mask==0:
                continue
            W = [(u,d) for u,d in P if d & mask and u in same[x,y]]
            j = len(W)
            check(j <= 2)
            hist[j] += 1
            if j==2:
                (u,r),(v,s)=W
                check(mask==3 and {r,s}=={1,2})
                check(line(u,v,x) and line(u,v,y))
    check(all(hist))
    print("prefix classes",len(cont),"prediction pair witness histogram",hist)


def mesh():
    # Verify the line mesh on both colours, including all four charts.
    n=14
    V=list(product(range(n),repeat=2))
    checks=0
    for a,b in combinations(range(1,8),2):
        if gcd(a,b)>1:
            continue
        for A,B in [(b,a),(b,-a),(a,b),(-a,b)]:
            for p in [None,0,1]:
                U=[(i,j) for (i,j) in V if p is None or (i+j)%2==p]
                offsets = sorted({A*i+B*j for i,j in U})
                e = 2 if p is not None and a%2 and b%2 else 1
                check(gcd(*(v-offsets[0] for v in offsets))==e)
                # Offset batches may contain gaps near the corners.
                lines=defaultdict(list)
                for i,j in U:
                    lines[A*i+B*j].append((i,j))
                for L in lines.values():
                    for (i,j),(u,v) in zip(L,L[1:]):
                        d=2 if p is not None else 1
                        check((i-u)**2+(j-v)**2 == (d//e)**2*(a*a+b*b))
                checks+=1
    print("direction / colour meshes",checks)


def main():
    for n in [4,5]:
        for p in [None,0,1]:
            case(n,p)
    multiplicity()
    mesh()
    print("PASS exact small-board identities")


if __name__=="__main__":
    main()
