"""Finite cross-check. Standard Python, no packages. No search used in the lower bound."""
from itertools import combinations
from collections import Counter
from math import comb


def weight(n):
    return n*(n-2)+(n%2)


def check_triangle(points, infinity, heavy):
    """Find a projective map from the normalized set to the subgroup example."""
    assert len(heavy) == 2
    def coefficients(index):
        m,b = divmod(index,7)
        return (1,0,-b) if m == 7 else (-m,1,-b)
    rows = [(0,0,1)] + [coefficients(j) for j in heavy]
    (_,_,_), (a,b,_), (c,d,_) = rows
    assert (a*d-b*c) % 7
    vectors = [(x,y,1) for x,y in points]
    vectors += [(1,m,0) if m != 7 else (0,1,0) for m in infinity]
    def canon(p):
        s = next(x for x in p if x % 7)
        return tuple(x*pow(s,-1,7) % 7 for x in p)
    target = {canon(p) for t in (1,2,4) for p in ((0,1,t),(t,0,1),(1,t,0))}
    for u in range(1,7):
        for v in range(1,7):
            transformed = {canon([scale*sum(a*b for a,b in zip(row,p))
                                   for row,scale in zip(rows,(1,u,v))])
                           for p in vectors}
            if transformed == target:
                return
    raise AssertionError(points)


def search(q, infinity):
    # Fix three of the selected directions and translate one affine point to zero.
    # The fourth direction, if present, is enumerated without symmetry reduction.
    c = len(infinity)
    target = 2*q-2
    pts = [(x,y) for x in range(q) for y in range(q)]
    n = q+2-c
    pencils = [[m*q+((y-m*x)%q) for m in range(q)]+[q*q+x] for x,y in pts]
    load = [int(i in infinity) for i in range(q+1) for _ in range(q)]
    for j in pencils[0]:
        load[j] += 1
    counter, examples = Counter(), {}
    chosen = [0]

    def visit(start,cost):
        if len(chosen)==n:
            odd = sum(v%2 for v in load) + c%2
            assert odd==cost
            heavy = [j for j,s in enumerate(load) if s>=3]
            assert max(load)<=c
            # An arc after deleting one point iff all rich lines meet
            # in the same selected direction at infinity.
            common = any(all(j//q==i for j in heavy) for i in infinity)
            key = (cost,common,tuple(sorted([c]+[load[j] for j in heavy])))
            if not common:
                assert q == 7 and c == 3
                check_triangle([pts[i] for i in chosen],infinity,heavy)
            counter[key] += 1
            examples.setdefault(key,[pts[i] for i in chosen])
            return
        for i in range(start,len(pts)-(n-len(chosen))+1):
            new = cost
            for j in pencils[i]:
                v = load[j]
                if v==c:
                    break
                if v>=2:
                    new += weight(v+1)-weight(v)
                    if new>target:
                        break
            else:
                for j in pencils[i]:
                    load[j] += 1
                chosen.append(i)
                visit(i+1,new)
                chosen.pop()
                for j in pencils[i]:
                    load[j] -= 1

    visit(1,weight(c))
    print(q, infinity, comb(q*q-1,n-1),'candidates', sum(counter.values()),'kept')
    for key in sorted(counter):
        print(' ',key,counter[key],examples[key])
        assert key[0]==target
    return counter


if __name__=='__main__':
    for p in (3,5,7):
        print('order',p,'directions 0..p-1 denote slopes, p is vertical')
        stats = search(p,(0,1,p))
        if 2*p-2>=8:
            for a in range(2,p):
                stats.update(search(p,(0,1,a,p)))
        print('normalized counts',dict(stats))
        if p==7:
            n = sum(v for (cost,common,pattern),v in stats.items() if not common)
            assert n==12
            print('PASS all',n,'exceptional normalized sets map to the subgroup triangle')
