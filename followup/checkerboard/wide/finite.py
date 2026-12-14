"""Supplement for the explicit n-71 bound. Reuse the directed integer verifier."""
from math import gcd
from universal import constants,rows,tail,finite,Q

R=24
THRESHOLD=92
SPECIAL={(2,1),(3,1)}


def check():
    constants()
    data=rows()
    tail(data)
    if 19*(R+THRESHOLD)>R*THRESHOLD:
        raise ValueError('tail inequality')
    kept=0
    leaves=0
    for a in range(2,THRESHOLD):
        for b in range(1,a):
            C=1+(a+b)%2
            if gcd(a,b)>1 or a*C>=THRESHOLD:
                continue
            if (a,b) in SPECIAL:
                n,z=finite(a,b,data)
                if z>C*Q: raise ArithmeticError('special cap')
            else:
                n,z=finite(a,b,data,R)
                if z*(2*R+C*(a+b))>2*R*C*Q:
                    raise ArithmeticError('square bound')
            kept+=1
            leaves+=n
    print('PASS',kept,'directions,',leaves,'subintervals, radius',R,flush=True)


if __name__=='__main__':
    check()
