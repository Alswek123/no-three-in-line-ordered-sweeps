"""Census of upper covers and matching packings at crossings for 2 <= n <= 1000.
Standard library only. This script does not call the optimizer.
"""
from fractions import Fraction
import json
from pathlib import Path
from boards import check_packing

root = Path(__file__).parent
crossings = [(5,1),(189,0),(293,0),(397,0),(501,0),(709,0),(865,1),(931,1)]


def require(t, label):
    if not t:
        raise ArithmeticError(label)


def above(Q,n):
    # Compare Q/n with the middle root. The cubic is strictly decreasing
    # throughout [1.57,1.58] and has opposite signs at these two endpoints.
    a,b = Q.numerator, n*Q.denominator
    if 100*a <= 157*b:
        return False
    if 100*a >= 158*b:
        return True
    f = 401*a**3-1744*a*a*b+2240*a*b*b-768*b**3
    require(f != 0,'rational root')
    return f < 0


def archive(row,n,e):
    require((row['n'],row['e'])==(n,e),'old identity')
    d = row['fourDen']
    require(type(d) is int and d>0,'old scale')
    loads = {}
    for a,b,c,m in row['fourPrices']:
        require((a,b) in [(1,0),(0,1),(1,1),(1,-1)],'line')
        require(all(type(x) is int for x in [a,b,c,m]) and m>0,'mass')
        key = a,b,-c
        loads[key]=loads.get(key,0)+m
    for i in range(n):
        for j in range((e-i)%2,n,2):
            h = (loads.get((1,0,i),0)+loads.get((0,1,j),0)
                 +loads.get((1,1,i+j),0)+loads.get((1,-1,i-j),0))
            require(h>=d,'early cover')
    return Fraction(2*sum(loads.values()),d)


def invoice(row,n,e):
    side,colour,den,K,l,a,u,d1,b1,*extra = map(int,row.split())
    require((side,colour)==(n,e) and den>0,'header')
    if n%2:
        require(len(extra)==e,'parity')
        d2,b2 = d1,b1
        tau = extra[0] if e else 0
    else:
        d2,b2 = extra
        tau = 0
    def diag(j,d,z,b):
        x = abs(j)
        m = b+u*x if 3*n<=10*x<=5*n else 0
        return max(0,d-2*K*x*x,den-2*a-z-2*K*x*x-2*l*x,m)
    def axis(i):
        x = abs(2*i+1-n)
        p = K*x*x+l*x+a+(-1)**i*tau if 5*x>=n else 0
        return max(0,p,den-b1-b2-u*x)
    H = list(map(axis,range(n)))
    # Use signed indices for the levels without folding. Prices are
    # nonnegative integers by construction, in units of 1/den.
    R = [diag(j,d1,d2,b1) if (j-n+1-e)%2==0 else 0 for j in range(1-n,n)]
    S = [diag(j,d2,d1,b2) if (j-e)%2==0 else 0 for j in range(1-n,n)]
    # Swapping coordinates and reversing both preserves every price sum.
    # Take j <= i and i+j <= n-1. On odd boards each single reflection
    # works too, giving the smaller sector j <= i <= (n-1)/2.
    for i in range((n+1)//2 if n%2 else n):
        need = den-H[i]
        for j in range((e-i)%2,min(i+1,n-i),2):
            if R[i+j]+S[i-j+n-1]+H[j] < need:
                raise ArithmeticError(('uncovered',n,e,i,j))
    return Fraction(2*(2*sum(H)+sum(R)+sum(S)),den)


def witness(n,e,Q):
    if n==5:
        # One orbit has all eight points.
        k=d=1
        weights={(2,1):1}
    else:
        data=(root/f'board{n}.txt').read_text(encoding='ascii').splitlines()
        N,E,k,d=map(int,data.pop(0).split())
        require((N,E)==(n,e),'packing identity')
        weights={}
        for row in data:
            x,y,m=row.split()
            weights[int(x),int(y)]=d if m=='*' else int(m)
        require(len(weights)==len(data),'repeated orbit')
    count,slopes=check_packing(n,e,k,d,weights,Q)
    print(n,e,'value',Q,'occupied',count,'slope representatives',slopes,'site cap 1/'+str(k))


def census(extra=None):
    old=iter((root/'early.txt').read_text(encoding='ascii').splitlines())
    new=iter((root/'coefficients.txt').read_text(encoding='ascii').splitlines())
    found=[]
    total=0
    for n in range(2,1001):
        for e in range(1+n%2):
            Q=archive(json.loads(next(old)),n,e) if n<36 else invoice(next(new),n,e)
            if extra is not None:
                extra(n,e,Q)
            if above(Q,n):
                found.append((n,e))
                witness(n,e,Q)
            if (n,e) in [(81,0),(161,0),(241,0),(321,0)]:
                witness(n,e,Q)
            total+=1
    require(next(old,None) is None and next(new,None) is None,'unused rows')
    require(found==crossings and total==1498,'coverage')
    print('PASS',total,'representatives at sides 2 through 1000')
    print('PASS all covers checked and all eight crossings attained under every slope')
    print('PASS all four values in the paper comparison attained under every slope')


if __name__ == '__main__':
    census()
