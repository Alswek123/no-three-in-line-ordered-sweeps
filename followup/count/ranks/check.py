"""Replay all rank-time inequalities, including a second test in the
degree-three Bernstein basis.  Uses no nonstandard Python packages."""
from rankeuler import F,bound,need
from decimal import Decimal,localcontext

def icbrt(x):
    # Monotone integer Newton iteration from above, distinct from root().
    if x == 0: return 0
    y=1<<((x.bit_length()+2)//3)
    while True:
        z=(2*y+x//(y*y))//3
        if z>=y: break
        y=z
    need(y**3<=x<(y+1)**3)
    return y

def test(k,N,T,M):
    B=M**3
    start=[0]*N
    def check(t,r,w):
        nonlocal start
        need(r==start and len(w)==N and all(x>=0 for x in w))
        need(w==sorted(w,reverse=True))
        d=3*k.denominator*T*N*N
        # Three times the normalized coefficient of the cubic.
        m=18*k.numerator*(t-1)
        u=0; g=0
        for i in range(N):
            v=u+icbrt(min(w[i],r[i]))
            z=B+T*(r[i]-w[i])
            # Scale by denominator*T*N*N and 3 for the interior coefficients.
            need(m*u*u*u>=d*g and m*v*v*v>=d*(g+z))
            need(m*u*u*v>=(d//3)*(3*g+z) and m*u*v*v>=(d//3)*(3*g+2*z))
            u=v; g+=z
        start=w
    value,digest=bound(k,N,T,M,observe=check)
    need(value==F(sum(start),N*B))
    return value,digest

# K, maximum c, coefficient in the final exponent, use the support table.
cases=[
 ('ordinary','1.046445','2','1.075',False),
 ('permutation','0.261611','1','0.794',False),
 ('one-colour','1.300925','1.5768234','0.788',False),
 ('contact','1.86','1.5768234','0.697',True)]
if __name__=='__main__':
    for label,k,c,claim,contact in cases:
        k,c,claim=map(F,(k,c,claim))
        d=2 if label in ('one-colour','contact') else 1
        if not contact:
            need(k*(F(355,113))**2<d*c*c*F('2.582'))
        y,digest=test(k,192,3000,10**6)
        table=F({'ordinary':'1.074919','permutation':'0.793081',
                 'one-colour':'0.787836','contact':'0.696520'}[label])
        need(y*c<table<claim)
        with localcontext() as ctx:
            ctx.prec=12
            print(label,'K',k,'integral',y,'exponent',Decimal(y.numerator*c.numerator)/(y.denominator*c.denominator),'<',claim,flush=True)
        print('node digest',digest,flush=True)
    print('PASS')
