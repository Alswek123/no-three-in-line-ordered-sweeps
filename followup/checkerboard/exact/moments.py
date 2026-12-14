"""Independent exact check by Dirichlet moments. No imports from the slice proof."""
from math import comb, lcm
from pathlib import Path

# Work in the integer basis 1,t,t^2 with t=w-4, t^3=18-24t-12t^2.
O = (0,0,0)
I = (1,0,0)


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def scale(n,a):
    return tuple(n*x for x in a)


def minus(a,b):
    return plus(a,scale(-1,b))


def times(a,b):
    z = [0]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j] += x*y
    for i in (4,3):
        for j,r in enumerate((18,-24,-12)):
            z[i-3+j] += z[i]*r
    return tuple(z[:3])


def positive(v):
    # Reduce to a sign check at endpoints of a rational isolating interval.
    lo,hi = 0,1
    d = 1
    for _ in range(300):
        x,y,z = v
        if x*d*d+min(y*d*lo,y*d*hi)+min(z*lo*lo,z*hi*hi) > 0:
            return True
        d *= 2
        mid = lo+hi
        f = mid**3+12*mid*mid*d+24*mid*d*d-18*d**3
        lo,hi = (mid,2*hi) if f < 0 else (2*lo,mid)
    return False


def load_table(path=Path(__file__).with_name('triangles.txt')):
    data = path.read_text(encoding='ascii')
    rows = [list(map(int,r.split())) for r in data.splitlines()]
    den = lcm(*(r[3] for r in rows))
    atoms = []
    for r in rows:
        if len(r) != 28:
            raise ValueError('row length')
        vals = []
        for i in range(0,28,4):
            x,y,z,d = r[i:i+4]
            k = den if i == 0 else 90
            if d <= 0 or k%d:
                raise ValueError('denominator')
            vals.append(scale(k//d,(x+4*y+16*z,y+8*z,z)))
        wt,x,y,u,v,r,s = vals
        if not positive(wt):
            raise ValueError('weight')
        area = minus(times(minus(u,x),minus(s,y)),times(minus(v,y),minus(r,x)))
        if area == O:
            raise ValueError('degenerate')
        # The marked vertex occurs twice in the simplex representation.
        atoms.append((wt, (x,x,u,r), (y,y,v,s)))
    return atoms,den


def test(label, mixture, intervals, den):
    roots = {p for _,values in mixture for p in values}
    roots.update(v for pair in intervals for v in pair)
    # Clearing a common denominator with exponent 4 at each projected vertex
    # and each target endpoint suffices, including possible repeated knots.
    size = 4*len(roots)
    lhs = [O]*size
    for mass,points in mixture:
        seq = [mass]+[O]*(size-1)
        for p in points:
            for j in range(1,size):
                seq[j] = plus(seq[j],times(p,seq[j-1]))
        lhs = [plus(l,r) for l,r in zip(lhs,seq)]
    powers = {p:I for lr in intervals for p in lr}
    for j in range(size):
        for p,v in powers.items():
            powers[p] = times(p,v)
        rhs = O
        for l,r in intervals:
            rhs = plus(rhs,minus(powers[r],powers[l]))
        if scale(90*(j+1),lhs[j]) != scale(den*comb(j+3,3),rhs):
            raise ValueError((label,j))
    print('PASS',label, size,'exact moments')


if __name__ == '__main__':
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument('--wide',action='store_true')
    args = parser.parse_args()
    base = Path(__file__).resolve().parent
    path = base.parent/'wide'/'wide.txt' if args.wide else base/'triangles.txt'
    atoms,den = load_table(path)
    unit = [(O,(90,0,0))]
    a,b,q = (30,45,5),(0,15,0),(150,-15,-5)  # endpoints multiplied by 90
    test('first coordinate',[(z,x) for z,x,y in atoms],unit,den)
    test('second coordinate',[(z,y) for z,x,y in atoms],unit,den)
    test('pooled diagonals',
         [(z,tuple(op(u,v) for u,v in zip(x,y)))
          for z,x,y in atoms for op in (plus,minus)],
         [(scale(-1,a),scale(-1,b)),(b,q)],den)
