"""A finite example of the pricing-to-mixture algorithm in Balance.pdf.

The small example uses enumeration to answer prices. It tests the rational
correction, including a tiny entry, without invoking a large-n threshold.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm
from pathlib import Path
import sys

P = [(x,y) for x in (0,2,4) for y in (0,2,4)]+[(6,0)]
n = 7
s = len(P)-1
indices = range(s)
tau = Q(1,8)
p = Q(1,100003)
weights = [Q(i,16) for i in (9,7,9,7,6,7,8,8,7)]+[p]
weights[0] -= p
M = sum(weights)
k = int(M)
theta = M-k


def require(ok,error):
    if not ok:
        raise ArithmeticError(error)


def legal(S):
    for a,b,c in combinations(sorted(S),3):
        (x,y),(u,v),(z,t) = P[a],P[b],P[c]
        if (u-x)*(t-y)==(v-y)*(z-x):
            return False
    return True


def nested():
    for big in combinations(range(len(P)),k+1):
        if legal(big):
            for small in combinations(big,k):
                yield small,big


def entry(pair,i):
    small,big = pair
    return (1-theta)*(i in small)+theta*(i in big)


def deposit(law,pair,mass):
    law[pair[0]] += (1-theta)*mass
    law[pair[1]] += theta*mass


def eliminate(rows,cols):
    # Row reduction over Q. A missing pivot will be a free variable.
    A = [[Q(v) for v in row] for row in rows]
    pivots = []
    for j in range(cols):
        h = len(pivots)
        i = next((i for i in range(h,len(A)) if A[i][j]),None)
        if i is None:
            continue
        A[i],A[h] = A[h],A[i]
        A[h] = [v/A[h][j] for v in A[h]]
        for i in range(len(A)):
            if i!=h and A[i][j]:
                A[i] = [x-A[i][j]*y for x,y in zip(A[i],A[h])]
        pivots.append(j)
    return A,pivots


def compress(law):
    # Eliminate affine dependencies on at most |P|+2 sets each time.
    out = {S:m for S,m in law.items() if m}
    while len(out)>len(P)+1:
        cols = sorted(out)[:len(P)+2]
        A = [[1]*len(cols)]+[[int(i in S) for S in cols] for i in range(len(P))]
        E,piv = eliminate(A,len(cols))
        j = next(j for j in range(len(cols)) if j not in piv)
        c = [Q(0)]*len(cols)
        c[j]=Q(1)
        for i,b in enumerate(piv):
            c[b]=-E[i][j]
        require(all(sum(x*y for x,y in zip(row,c))==0 for row in A),'dependence')
        step = min(out[S]/z for S,z in zip(cols,c) if z>0)
        for S,z in zip(cols,c):
            out[S]-=step*z
            require(out[S]>=0,'sign')
            if out[S]==0:
                del out[S]
    return out


def price_columns(target,answers,den):
    # Entries of every mean row are scaled by a common denominator.
    x = [int(v*den) for v in target]
    require([Q(v,den) for v in x]==target,'integer target')
    w = [0]*s
    chosen = Counter()
    for step in range(1,int(16*s**3/tau**2)+1):
        idx = max(range(len(answers)),key=lambda z:sum(w[i]*answers[z][i] for i in indices))
        a = answers[idx]
        require(sum(w[i]*(x[i]-a[i]) for i in indices)<=0,'price response')
        chosen[idx]+=1
        w = [r+v-u for r,v,u in zip(w,x,a)]
        require(sum(z*z for z in w)<=step*s*den**2,'energy')
        if max(map(abs,w))*4*s*tau.denominator <= den*step*tau.numerator:
            return chosen,[target[i]-Q(w[i],den*step) for i in indices],step
    raise ArithmeticError('column accuracy')


def check(out):
    require(all(w>0 and len(S) in (k,k+1) and legal(S) and len(set(S))==len(S)
                and all(i in range(len(P)) for i in S) for S,w in out.items()),'support')
    require(sum(out.values())==1,'normalization')
    require(sum(t for S,t in out.items() if len(S)==k+1)==theta,'two sizes')
    for i in range(len(P)):
        require(sum(t for S,t in out.items() if i in S)==weights[i],'marginal')
    require(all((x+y)%2==0 for x,y in P),'fixed colour')


def boxes(out):
    maximum = Q(0)
    count = 0
    for (a,b),(c,d) in product(combinations(range(n+1),2),repeat=2):
        region = {i for i,(x,y) in enumerate(P) if a<=x<b and c<=y<d}
        target = sum(weights[i] for i in region)
        maximum = max(maximum,*(abs(len(region.intersection(S))-target) for S in out))
        count+=1
    print('rectangles',count,'largest absolute discrepancy',maximum)


def main():
    require(0<p<Q(1,n**5) and sum(weights)==Q(17,4),'input')
    pairs = list(nested())
    reserved = next(a for a in pairs if s in a[0])
    others = [a for a in pairs if s not in a[1]]
    base = [(weights[i]-p*entry(reserved,i))/(1-p) for i in indices]
    require(sum(base)==M,'donor reserve')
    targets = [[w+tau*(int(i==j)-Q(1,s)) for i,w in enumerate(base)] for j in indices]
    require(all(0<x<1 for target in targets for x in target),'box')
    D = lcm(theta.denominator,*(x.denominator for t in targets for x in t))
    scaled = [[int(entry(a,i)*D) for i in indices] for a in others]
    print('n',n,'sites',len(P),'total',M,'small mass',p,'nested donor pairs',len(others))
    print('reserve',*reserved)
    calls = []
    mixtures = []
    columns = []
    for target in targets:
        counter,col,steps = price_columns(target,scaled,D)
        require(sum(col)==M,'column sum')
        for i in indices:
            require(sum(Q(v,steps)*entry(others[z],i) for z,v in counter.items())==col[i],
                    'recovered column')
        calls.append(steps)
        mixtures.append(counter)
        columns.append(col)
    E = [[(columns[j][i]-targets[j][i])/tau for j in indices] for i in indices]
    row_sum = max(sum(map(abs,u)) for u in E)
    require(0<row_sum<=Q(1,4) and all(sum(row[j] for row in E)==0 for j in indices),'error')
    print('price calls',*calls,'total',sum(calls),'max error row sum',row_sum)
    A = [[E[i][j]+(i==j) for j in indices]+[Q(1,s)] for i in indices]
    mat,piv = eliminate(A,s)
    require(len(piv)==s,'rank')
    y = [r[-1] for r in mat]
    require(sum(y)==1 and min(y)>=Q(2,3*s),'solution')
    require(any(sum(u[i] for u in columns)/s!=base[i] for i in indices),'uncorrected mixture')
    require(all(sum(y[j]*columns[j][i] for j in indices)==base[i] for i in indices),'centre')
    law = Counter()
    deposit(law,reserved,p)
    for v,mix,h in zip(y,mixtures,calls):
        for j,a in mix.items():
            deposit(law,others[j],(1-p)*v*a/h)
    check(law)
    out = compress(law)
    check(out)
    print('support',len(law),'compressed',len(out),'size probabilities',1-theta,theta)
    boxes(out)
    content = 'probability\tsite indices (zero-based)\n'
    for S,z in sorted(out.items()):
        content+=str(z)+'\t'+' '.join(map(str,S))+'\n'
    path = Path(__file__).with_name('law.tsv')
    if sys.argv[1:]==['--write']:
        path.write_bytes(content.encode('ascii'))
    require(path.read_text(encoding='ascii')==content,'law.tsv')
    print('PASS exact prices, positive rational correction, compression and all site probabilities')


if __name__=='__main__':
    main()
