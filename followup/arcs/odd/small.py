"""Finite cross-check. Standard Python, no packages. No search used in the lower bound."""
from itertools import combinations
from collections import Counter
from math import comb


def weight(n):
    return n*(n-2)+(n%2)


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
