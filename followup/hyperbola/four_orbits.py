"""Maximum for four residue classes linked by the two diagonal involutions."""
from functools import lru_cache
from itertools import combinations
def solver(m):
    # A single support runs from 0 to m-1 in each coordinate, with possibly
    # its last row, its last column, or both absent.
    coords=[(i,j) for i in range(m) for j in range(m)]
    L=2*m-1
    def data(Q):
        X=[0]*m;Y=[0]*m;A=[0]*L;B=[0]*L
        need=0
        for i,j in Q:
            X[i]+=1;Y[j]+=1;A[i-j+m-1]+=1;B[i+j]+=1
            if max(X[i],Y[j],A[i-j+m-1],B[i+j])>2:return
            if i==m-1:need|=1
            if j==m-1:need|=2
        return (len(Q),need,A,B)
    patterns=[p for k in range(2*m,-1,-1) for Q in combinations(coords,k) if (p:=data(Q))]
    W=[p[0] for p in patterns]
    allbits=(1<<len(W))-1
    def bits(cond):
        b=bytearray((len(W)+7)//8)
        for i,p in enumerate(patterns):
            if cond(p):b[i//8]|=1<<(i%8)
        return int.from_bytes(b,'little')
    def links(k,d):
        masks=[[bits(lambda p:p[k][t]<=2-a) for a in (0,1,2)] for t in range(L)]
        @lru_cache(None)
        def mask(row):
            b=allbits
            for t,a in enumerate(row):
                if a and 0<=t-d<L:b &= masks[t-d][a]
            return b
        return [mask(tuple(p[k])) for p in patterns]
    M={(k,d):links(k,d) for k in (2,3) for d in (-1,0,1)}
    classes={s:[i for i,p in enumerate(patterns) if not (p[1]&~s)] for s in range(4)}
    allow={s:bits(lambda p:not (p[1]&~s)) for s in range(4)}
    def top(mask):
        if not mask:raise ArithmeticError("missing empty pattern")
        return W[(mask&-mask).bit_length()-1]
    @lru_cache(None)
    def best(U,V,F,G,a,b,c,d):
        X,Y,H,T=M[2,a],M[3,-b],M[3,c],M[2,-d]
        result=0
        cap=top(allow[V])+top(allow[F])+top(allow[G])
        for i in classes[U]:
            if W[i]+cap<=result:break
            u,v=X[i]&allow[V],H[i]&allow[F]
            hi=W[i]+top(u)+top(v)
            for j in classes[G]:
                if hi+W[j]<=result:break
                result=max(result,W[i]+W[j]+top(u&Y[j])+top(v&T[j]))
        return result
    @lru_cache(None)
    def num(A,B):
        (x,i),(v,j),(w,k),(e,l)=A
        (z,f),(g,h),(y,r),(u,s)=B
        return best(i+2*r,s+2*j,f+2*k,l+2*h,(x-y)-(u-v),(u+v)-(e+g),(x+y)-(z+w),(z-w)-(e-g))
    return num,best,len(patterns)
