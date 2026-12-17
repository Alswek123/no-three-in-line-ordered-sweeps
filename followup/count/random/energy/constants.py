"""Use only rational arithmetic. The two energy hypotheses are checked
by energy/dualcube.py and energy/uncapped.py respectively.
"""
from fractions import Fraction as Q


def atan_bounds(t):
    # Truncations after even and odd numbers of terms.
    lo = sum(Q((-1)**k, (2*k+1)*t**(2*k+1)) for k in range(16))
    return lo, lo+Q(1,33*t**33)


a,b = atan_bounds(5)
c,d = atan_bounds(239)
# Machin identity pi = 16 atan(1/5) - 4 atan(1/239).
pi_lo,pi_hi = 16*a-4*d,16*b-4*c
I_lo,I_hi = Q(25820657,10**7),Q(25829736,10**7)
for index,lower,upper in [(1,138221,138246),(2,97737,97755)]:
    if not (0 < Q(lower,100000)**2 < pi_lo**2/(2*index*I_hi)
            < pi_hi**2/(2*index*I_lo) < Q(upper,100000)**2):
        raise ArithmeticError("invalid constant interval")
    print("PASS d",index,"coefficient between",lower,"and",upper,"times 10^-5")
