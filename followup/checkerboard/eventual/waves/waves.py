"""The three limiting error functions in the cubic field. Python 3.10+."""
from algebra import K, a, b, w


m = 1/(a+4*b+2)
h = 2*b*m
L = 2*(m+h)
M = L-m
G = 1-m-L/2
F = L-h/2
E = L+h/2
gamma = (G*G-15*h*h/4)/(2*G-4*h)
omega = 2*L*L-3*gamma*L+G*(2*gamma-G)
c = (1-gamma)/omega
lm = (gamma-2*h)/omega
lg = (G-gamma)/omega
lf = h/(2*omega)
la = 2*(L-gamma)/omega
weights = lm,lm,la,lg,lf,lf
cuts = m,M,L,G,F,E
alpha = 2*L
HALF = K(1)/2
SIXTH = K(1)/6
TWO = K(2)


def require(t, label):
    if not t:
        raise ArithmeticError(label)


def fl(x):
    if isinstance(x, int):
        return x
    if not (x.y or x.z):
        return x.x//x.d
    # Isolate the real root to a precision chosen from the data.
    size = abs(x.y)+10*abs(x.z)
    den = 1 << max(0, 3+size.bit_length()-x.d.bit_length())
    l,r = 4*den,5*den
    while r-l > 1:
        w0 = (l+r)//2
        if w0**3-24*w0*den**2+14*den**3 < 0:
            l = w0
        else:
            r = w0
    t = (x.x*den**2+x.y*l*den+x.z*l*l)//(x.d*den**2)
    return t-1 if x < t else t+1 if x >= t+1 else t


def dec(x, places=12):
    if x < 0:
        return '-'+dec(-x,places)
    n = fl(x*10**places+HALF)
    return f'{n//10**places}.{n%10**places:0{places}d}'


def absval(x):
    return x if x >= 0 else -x


def r(x):
    return x-fl(x+HALF)


def P(x):
    s = r(x)
    return s*s-SIXTH


def W(x):
    j = fl(x+HALF)
    return (4*(j%2)-2)*(x-j)


def phase(d, y, residue):
    # y = nL/2, d = nm/2-y/2.  The six phases are in the order of cuts.
    d,y = K()+d,K()+y
    return y/2+d, y/2-d, y, K(residue)/2-y-d, y+d/2, y-d/2


def extra(x,t):
    u,v = r(x),r(t)
    if u*v <= 0:
        return K()
    p,q = 2*absval(u),2*absval(v)
    return min(p,q,1-p,1-q)


def signed(t,residue):
    return 1-residue//2*2+W(t[3])-W(t[4])+W(t[5])


def value(d,y,residue,e):
    t = phase(d,y,residue)
    if residue%2 == 0:
        diag = sum(s*(P(x)+P(x-HALF)) for s,x in zip(weights[:3],t[:3]))
        ax = 2*sum(s*P(x-HALF) for s,x in zip(weights[3:],t[3:]))
        return 4*(diag+ax+lm*extra(t[0],t[1])-c/6)
    diag = sum(s*P(x-HALF*e) for s,x in zip(weights[:3],t[:3]))
    ax = sum(s*P(x) for s,x in zip(weights[3:],t[3:]))
    offset = e*lf*absval(signed(t,residue))/2
    return 8*(diag+ax-c/12-offset)


def predicted(n,e):
    return value(n*m/2-n*L/4,n*L/2,n%4,e)
