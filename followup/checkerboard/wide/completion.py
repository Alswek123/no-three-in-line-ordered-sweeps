"""Small checks of the regular-completion construction in rounding.md."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def require(test):
    if not test:
        raise ValueError('failed regular completion test')


def prime_above(d):
    return next(q for q in range(d,2*d) if all(q%t for t in range(2,q)))


def check(r,d,n,edges):
    deg = Counter(v for edge in edges for v in edge)
    q = prime_above(d)
    a = n*d-r*len(edges)
    enlarged = []
    for x,y in product(range(q),range(d)):
        for edge in edges:
            enlarged.append([(v,x,y) for v in edge])
        for v in range(n):
            for j in range(d-deg[v]):
                enlarged.append([(v,x,y)]+[(v,j,t,(x+t*y)%q) for t in range(r-1)])
    sizes = Counter(v for edge in enlarged for v in edge)
    pairs = Counter(frozenset(p) for edge in enlarged for p in combinations(edge,2))
    N = q*d*n+(r-1)*q*a
    require(all(len(set(e))==r for e in enlarged))
    require(max(pairs.values())==1 and len(sizes)==N and set(sizes.values())=={d})
    require(N-r*q*a==r*q*len(edges) and r*len(enlarged)==N*d)
    return N,len(enlarged)


def tests():
    require(Fraction(2,3)-Fraction(1,3*(4**3-2*4**2-4+4))==Fraction(21,32))
    count = vertices = edges = 0
    for r in range(4,9):
        for d in range(r,12):
            # A star of full degree, isolated vertices, a disjoint edge.
            star = [[0]+[1+i*(r-1)+t for t in range(r-1)] for i in range(d)]
            m = 1+d*(r-1)
            for H in [[],star[:1],star[:d//2],star+[list(range(m,m+r))]]:
                a,b = check(r,d,m+r+2,H)
                count += 1
                vertices += a
                edges += b
    print('PASS',count,'examples,',vertices,'vertices,',edges,'edges')
    print('k=4 exponent at the excluded endpoint 21/32')


if __name__=='__main__':
    tests()
