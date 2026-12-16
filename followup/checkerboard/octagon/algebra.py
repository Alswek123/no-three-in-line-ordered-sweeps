"""Independent polynomial checks for equations (2) and (5). Requires SymPy."""
from sympy import Rational as Q, symbols, integrate, rem, expand
t, s, a, z = symbols('t s a z')
cubic = t**3 + 12*t*t + 24*t - 18
lo, hi = (Q(v,10**18) for v in (576092348505451847,576092348505451848))
assert cubic.subs(t,lo)<0<cubic.subs(t,hi)
p = (411-252*t-34*t*t)/1203
h = (342-438*t-40*t*t)/1203
g = (450+690*t+74*t*t)/1203
ell = (26976+28050*t+2677*t*t)/55338
c, d = (1+p)/2-h, (1+p)/2+h
j = 1-2*h-ell
alpha = 2*(1-p)
PL = (s-p)*(2*ell-s-p)
P0 = PL.subs(s,c)+(ell-p)*(s-c)
PR = P0.subs(s,d)+(s-d)*(2-d-s)
q = ((s-ell)**2-(g-ell)**2)/2
Q0 = q.subs(s,p)+h*h/8+(p-ell)*(s-p)
T = PL.subs(s,c)+P0.subs(s,d)+Q0.subs(s,p)
u, v = a+z-1, 1+a-z

def identity(f, name):
    if rem(expand(f),cubic,t) != 0:
        raise ValueError(name)
    print('PASS',name)

def enclosed(f, low, high):
    terms = rem(expand(f),cubic,t).as_poly(t).terms()
    values = [(b*lo**i,b*hi**i) for (i,),b in terms]
    if not Q(low)<sum(map(min,values))<=sum(map(max,values))<Q(high):
        raise ValueError((f,low,high))

def primitive(f,left,right):
    I = integrate(expand(f),s)
    return I.subs(s,right)-I.subs(s,left)

if __name__ == '__main__':
    identity(401*alpha**3-1744*alpha**2+2240*alpha-768,'middle root polynomial')
    enclosed(alpha,'1.5768233968738','1.5768233968739')
    for poly, bound in [(p,211),(h,63),(g,724),(ell,795)]:
        enclosed(poly,Q(bound,1000),Q(bound+1,1000))
    enclosed(T,'.79','.79643')
    enclosed(P0.subs(s,d),'.34','.36')
    print('PASS rational enclosures')
    identity(j*j-(g-ell)**2-h*h/4,'balance')
    identity(P0-(s-c)*(s-c+j)-PL,'left parabola')
    identity(P0-(d-s)*(d-s+j)-PR,'right parabola')
    identity(Q0-q-(s-p+h/2)*(p+h/2-s)/2,'chord')
    Parea = primitive(PL,p,c)+primitive(P0,c,d)+primitive(PR,d,1)
    Qarea = primitive(q,0,p-h/2)+primitive(Q0,p-h/2,p+h/2)+primitive(q,p+h/2,g)
    identity(4*(Parea+Qarea)-alpha*T,'total integral')
    identity(PL.subs(s,a)+PR.subs(s,z)+q.subs(s,u)+q.subs(s,v)-T,'first contact')
    identity(P0.subs(s,a)+P0.subs(s,z)+Q0.subs(s,u)-T,'second contact')
