"""Finite stress tests for the stochastic identities in Balance.pdf.

Small inputs use artificial stopping thresholds, not the asymptotic parameters.
Both outcomes of every positive trial are visited. Standard library only.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, prod

P = ((0,0),(3,1),(6,2),(9,3),(2,0),(2,2),(4,0),(4,2),(6,0),(6,4))
I = range(len(P))
ONE = Q(1)
ZERO = Q(0)
H = 1
D = 1024
a = tuple(Q(i,1000) for i in (110,120,115,70,155,120,90,55,4,3))


def require(test, msg):
    if not test:
        raise ArithmeticError(msg)


def line(i,j):
    (x,y),(u,v) = P[i],P[j]
    dx,dy = u-x,v-y
    d = gcd(dx,dy)
    if dx<0 or dx==0 and dy<0:
        d = -d
    dx,dy = dx//d,dy//d
    return (dx,dy,x*dy-y*dx)


L = {(i,j):line(i,j) for i in I for j in I if i!=j}
V = defaultdict(set)
for (i,j),l in L.items():
    V[l].update((i,j))
meet = {v:[l for l in V if v in V[l]] for v in I}
height = {l:max(abs(l[0]),abs(l[1])) for l in V}
A = {l:sum(a[v] for v in V[l]) for l in V}
high = [(j,i,v) for j,i,v in combinations(I,3)
        if L[j,v]==L[i,v] and height[L[j,v]]>H]
pairs = list(combinations(I,2))
# Factor keys are (site, omitted line, payout rule). The third component
# is the mark Z, an ordinary payout B, or an integer specifying a later pivot.
def Z(i): return (i,None,'z')
def B(i): return (i,None,'x')
def O(i,l): return (i,l,'z')
def C(i,v): return (i,None,v)


keys = [Z(i) for i in I]+[B(i) for i in I]
keys += [O(i,l) for l in V for i in sorted(V[l])]
keys += sorted({C(j,v) for j,i,v in high})
keys = tuple(dict.fromkeys(keys))
lower = [(Z(v),O(i,L[i,v])) for i,v in pairs]
lower += [(Z(v),C(j,v),Z(i)) for j,i,v in high]
always = [(Z(v),B(j),Z(i)) for j,i,v in high]
terms = lower + always + [(Z(v),Z(i)) for i,v in pairs]
terms += [(B(i),Z(j),B(k)) for i,j,k in combinations((0,1,2,4,5,6),3)]
for v in I:
    rows = [(i,j) for j,i,w in high if w==v]
    for (i,j),(x,y) in combinations(rows,2):
        if len({i,j,x,y})==4:
            terms.append((Z(v),C(j,v),Z(i),C(y,v),Z(x)))
for l in V:
    for r in (2,3):
        for t in combinations(sorted(V[l]),r+1):
            terms.append(tuple(O(i,l) for i in t[:-1])+(Z(t[-1]),))


def mono(f,t):
    return prod((f[k] for k in t),start=ONE)


def run(name,threshold,s_pad,q_cap):
    obs = Counter()
    means = Counter()
    weight = ZERO
    smallest_drop = None

    def step(i,prob,active,f,F,S,Qvw,N,X,ps):
        nonlocal weight,smallest_drop
        if i==len(P):
            weight += prob
            obs['paths'] += 1
            require(all(sum(X[v] for v in V[l])==N[l]<=2 for l in V),'illegal')
            for v in I:
                require(X[v]<=a[v]*f[B(v)]<=2,'payout')
                require(ps[v]<=a[v]*f[Z(v)],'trial upper bound')
            for j,b,v in high:
                require(X[j]*ps[b] <= a[j]*f[C(j,v)]*a[b]*f[Z(b)],'high cover')
            for k in keys:
                means[k]+=prob*f[k]
            return
        if i not in active:
            step(i+1,prob,active,f,F,S,Qvw,N,X+[0],ps+[ZERO])
            return
        for l in meet[i]:
            require(N[l]<2 and F[l]>0,'saturated trial')
            require(f[Z(i)]==f[O(i,l)]*F[l],'omission')
        p = Q(int(D*a[i]*f[Z(i)]),D)
        require(0<=p<=Q(1,2),'trial probability')
        obs['turns']+=1
        later = active-{i}
        coeff = {l:(ONE if N[l]==1 else Q(1,2) if height[l]<=H else ZERO)
                 for l in meet[i]}
        touched = {j for j in later if coeff[L[i,j]]}
        moving = {k for k in keys if k[0] in touched and L[i,k[0]]!=k[1]}
        Sp = S.copy()
        stop = set()
        for l in meet[i]:
            Sp[l]+=p/F[l]
            if Sp[l]>A[l]+s_pad:
                stop.update(V[l])
        obs['by_line']+=len(stop & later)
        Qp = Qvw.copy()
        for v,w in combinations(sorted(touched),2):
            if L[i,v]!=L[i,w]:
                Qp[v,w]+=p
                if Qp[v,w]>q_cap:
                    stop.update((v,w))
                    obs['by_pair']+=1
        g = []
        states = []
        for x in (0,1):
            mult = {l:(1-coeff[l]*x)/(1-coeff[l]*p) for l in meet[i]}
            fp = f.copy()
            for k in moving:
                fp[k]*=mult[L[i,k[0]]]
            if p:
                fp[B(i)]*=x/p
                for key in keys:
                    if key[0]==i and type(key[2]) is int and not N[L[i,key[2]]]:
                        fp[key]*=x/p
            Fp,Np = F.copy(),N.copy()
            for l in meet[i]:
                Fp[l]*=mult[l]
                Np[l]+=x
                if height[l]<=H:
                    require(Fp[l]*(2-Sp[l])==2-Np[l],'short capacity')
                elif Np[l]<2:
                    require(1-Sp[l]<=1/Fp[l]<=1,'long capacity')
            future = {v for v in later-stop if 0<fp[Z(v)]<threshold}
            if x==0 or p:
                obs['retired']+=sum(fp[Z(v)]>=threshold for v in later)
            g.append(fp)
            states.append((future,Fp,Np))
        for k in keys:
            require((1-p)*g[0][k]+p*g[1][k]==f[k],'conditional mean')
        for t in terms:
            left = mono(f,t)
            cost = (1-p)*mono(g[0],t)+p*mono(g[1],t)
            b = sum(k in moving for k in t)
            require(cost*(1-p)**(b*(b-1))<=left,'joint discount')
            if t in lower:
                require(cost>=left,'signed product')
            if t in always and cost<left:
                obs['naive_decreases']+=1
                if smallest_drop is None or left-cost<smallest_drop:
                    smallest_drop = left-cost
            obs['product_steps']+=1
        for x,px in ((0,1-p),(1,p)):
            if px:
                future,Fp,Np = states[x]
                step(i+1,prob*px,future,g[x],Fp,Sp,Qp,Np,X+[x],ps+[p])

    step(0,ONE,set(I),dict.fromkeys(keys,ONE),dict.fromkeys(V,ONE),
         dict.fromkeys(V,ZERO),dict.fromkeys(pairs,ZERO),dict.fromkeys(V,0),[],[])
    require(weight==1 and all(means[k]==1 for k in keys),'terminal mean')
    print(name,*(str(k)+'='+str(obs[k]) for k in sorted(obs)))
    if smallest_drop is not None:
        print('smallest strict drop for the unmodified payout',smallest_drop)
    return obs


if __name__=='__main__':
    require(all((x+y)%2==0 for x,y in P),'colour')
    print('sites',len(P),'lines',len(V),'high triples',len(high),'products',len(terms))
    summary = run('no_stops',Q(10),ONE,Q(10))
    summary += run('local',Q(5,4),Q(1,1000),Q(1,5))
    summary += run('line',Q(10),Q(1,10000),Q(10))
    summary += run('early',Q(21,20),ONE,Q(1,20))
    for kind in ('by_line','by_pair','retired','naive_decreases'):
        require(summary[kind]>0,'unexercised branch '+kind)
    print('PASS full finite trees, all conditional checks, legal leaves and negative controls')
