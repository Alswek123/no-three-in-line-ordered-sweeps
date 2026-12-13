"""Recheck both ends of the global relaxation interval. Can take several minutes."""
from fractions import Fraction as Q
from pathlib import Path
import relax,tight

def check():
    base=Path(__file__).resolve().parent
    tight.verify(base/'u32.dat')
    mass,capacity,cube=relax.check(base/'ring160.dat')
    if (mass!=Q(11946561357,6400000000) or capacity!=Q(39999973,20000000)
        or cube!=Q(1842295606682193,10**14)):
        raise ValueError("unexpected primal witness statistics")
    if not Q(186665,100000)<mass<Q(186671,100000):
        raise ValueError("interval")
    print("PASS global relaxation bracket (1.86665, 1.86671]")

if __name__=='__main__':check()
