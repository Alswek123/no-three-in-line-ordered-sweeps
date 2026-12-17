from itertools import combinations
from collections import Counter

def graph():
    vertices = range(10)
    edges = ([(i, (i+1)%5) for i in range(5)]
        + [(i+5, (i+2)%5+5) for i in range(5)]
        + [(i, i+5) for i in range(5)])
    stars = [sum(1<<i for i, e in enumerate(edges) if v in e) for v in vertices]
    assert all(s.bit_count() == 3 for s in stars)
    return vertices, edges, stars

def supports(n, d):
    return [sum(1<<i for i in S) for j in range(d+1)
            for S in combinations(range(n), j)]

def petersen():
    vertices, edges, stars = graph()
    spectrum = {}
    cuts = Counter()
    for F in range(1<<10):
        cut = 0
        for v in vertices:
            if F >> v & 1:
                cut ^= stars[v]
        size = F.bit_count()
        cuts[size, cut.bit_count()] += 1
        if size == 10:
            assert cut == 0 and F & 1
        if 3 <= size <= 7:
            assert cut.bit_count() >= 5
        if cut.bit_count() <= 4 and size <= 5:
            assert size <= 2 and cut not in spectrum
            spectrum[cut] = (-1)**(F & 1)

    def psi(X):
        return spectrum.get(X, 0)

    basis = supports(len(edges), 2)
    nonzero = {(x, y) for x in basis for y in basis if psi(x ^ y)}
    classes = set()
    for x in basis:
        group = frozenset(y for y in basis if (x, y) in nonzero)
        assert x in group
        for y in group:
            assert all(psi(x ^ z) == psi(x ^ y) * psi(y ^ z) for z in basis)
        classes.add(group)
    shifts = 0
    for X in supports(len(edges), 4):
        for v, star in enumerate(stars):
            if (X ^ star).bit_count() <= 4:
                assert psi(X ^ star) == (-1)**(v == 0) * psi(X)
                shifts += 1
    assert sum(map(len, classes)) == len(basis)
    hist = sorted(Counter(map(len, classes)).items())
    print('PASS Petersen rows', len(basis), 'classes', len(classes), 'histogram', hist,
          'nonzero', len(nonzero), 'shifts', shifts,
          'small cuts',len(spectrum))


def rotations(n=101, M=3, den=211, win=27):
    """Use every nonzero numerator modulo 211 with w=1/27."""
    from math import gcd
    from collections import defaultdict
    assert 2*den < win*win and den <= M*n
    assert den > 2*n and 4*n//win <= 2*n
    num, energy, pairs, large = 0, 0, 0, 0
    for freq in range(1,den):
        assert gcd(freq,den)==1
        def star(a):
            return (2*a*freq+den)//(2*den)
        def err(a):
            return abs(freq*a-den*star(a))
        assert all(err(x)*M*n >= den for x in range(1,2*n+1))
        J = [x for x in range(1-n,n) if err(x)*win<=den]
        assert (len(J)-1)*win <= 2*M*n
        num+=1
        factors=defaultdict(list)
        for a in J:
            for b in J:
                g=gcd(a,b)
                if g:
                    h=max(abs(a),abs(b))//g
                    pairs+=1
                    if 2*h<win:
                        assert a*star(b) == b*star(a)
                        assert h*err(g)*win <= den
                        assert h*win <= M*n
                    else:
                        large+=1
                if a*b:
                    factors[a*b].append((a,b))
        for group in factors.values():
            for a,d in group:
                for b,c in group:
                    energy+=1
                    assert a*d==b*c
                    A,B,C,D=map(star,[a,b,c,d])
                    z=A*d+a*D-B*c-b*C
                    assert abs(z)*win <=4*n
                    assert abs(den*(A*D-B*C)-freq*z)*win*win <= 2*den
                    assert z==0 and A*D==B*C
                    assert ((a*B==b*A and c*D==d*C) or
                            (a*C==c*A and b*D==d*B))
    print('PASS good rotations',num,'ordered pairs',pairs,'wide',large,'multiplications',energy)

def capacities():
    from itertools import product
    values=0
    for a,b,c,x,y,z in product((-1,1),repeat=6):
        X,Y,Z=[(1+t)//2 for t in [a*x,b*y,c*z]]
        if x*y*z==-a*b*c:
            assert X*Y*Z==0
            assert 2-X-Y-Z==2*(1-X)*(1-Y)*(1-Z)
            values+=1
    print('PASS signed triples',values)

def trim():
    from itertools import product
    from math import factorial
    from fractions import Fraction as Q
    # Rows are integer outcome vectors with one common constant coordinate.
    # The last two coordinates suffice to trigger two different kinds of pivot.
    vectors=[(1,0,0),(1,1,0),(1,1000000,0),(1,0,1000000)]
    p=[Q(4999999,10000000),Q(4999999,10000000),Q(1,10000000),Q(1,10000000)]
    tests=[(0,1,0),(0,0,1)]
    r,M,K=3,1000000,100000
    B=factorial(r)*M**r
    Q0=2*B
    unit=[(1,0,0),(0,1,0),(0,0,1)]
    def det(X):
        (a,b,c),(d,e,f),(g,h,i)=X
        return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
    def potential(S):
        items=[(1,u) for u in unit]+[(Q0,vectors[i]) for i in S]
        return max(a*b*c*abs(det((x,y,z)))
                   for (a,x),(b,y),(c,z) in product(items,repeat=3))
    S=set(range(len(vectors)))
    seq=[potential(S)]
    for b in tests:
        val={i:abs(sum(x*y for x,y in zip(vectors[i],b))) for i in S}
        peak=max(val.values())
        if peak<=K*sum(p[i]*val[i] for i in S):
            continue
        loss={i for i in S if 2*r*val[i]>peak}
        assert K*sum(p[i] for i in loss)<=2*r
        S-=loss
        seq.append(potential(S))
        assert 2*seq[-1]<=seq[-2]
    assert len(seq)==3 and S=={0,1}
    assert all(K*p[i]>=1 for i in S)
    print('PASS pruning',len(seq)-1,'rounds, retained',sorted(S))

def powers():
    from fractions import Fraction as Q
    assert 2**21<Q(4288,1000)**10
    assert Q(4288,1000)-1-Q(299,100)*Q(11,10)==Q(-1,1000)
    assert 700*Q(299,100) -699*Q(2995,1000)<0
    s=Q(5002,1000)
    assert s+Q(995,1000)<6
    assert (1-s*9/(5*(2*s-1)))*30000>1
    print('PASS rational cutoffs')

if __name__=='__main__':
    powers()
    petersen()
    capacities()
    rotations()
    trim()
