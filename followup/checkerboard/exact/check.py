"""Exact primal certificate for the four-direction coefficient. Standard library."""
from pathlib import Path
from algebra import K, w, a, b, q
from slices import equations

m = 1/(a+4*b+2)
p = a*m
h = 2*b*m
c, d = p+m, 1-m
e, f, g = p-b*m, p+b*m, p+q*m
alpha = 2-2*p


def require(ok, label):
    if not ok:
        raise ValueError(label)


def constants():
    require(w*w*w-24*w+14 == 0 and 4 < w < 5, 'field')
    require(0 < b < a < 1 < q and 0 < m and 0 < h, 'scales')
    require(0 < p < c < d < 1 and 0 < e < f < g < 1, 'intervals')
    require(d-c == 2*h and f-e == h and c+d == 1+p, 'middle block')
    require(1-g > 2*h, 'upper axial band')
    require(4*(m+h) == alpha, 'mass')
    require(401*alpha*alpha*alpha-1744*alpha*alpha+2240*alpha-768 == 0,
            'cubic for alpha')
    require(K(15768233968738)/10**13 < alpha < K(15768233968739)/10**13,
            'root interval')


def read(path, expected=120):
    triangles, masses = [], []
    for j, line in enumerate(path.read_text(encoding='ascii').splitlines()):
        row = list(map(int,line.split()))
        require(len(row) == 28 and all(d > 0 for d in row[3::4]), ('format',j))
        r = [K(*row[i:i+4]) for i in range(0,28,4)]
        mass = r[0]
        T = [(r[i],r[i+1]) for i in (1,3,5)]
        (x,y),(u,v),(s,t) = T
        require((u-x)*(t-y) != (s-x)*(v-y), ('degenerate',j))
        require(mass > 0, ('nonpositive mass',j))
        require(all(0 <= x <= 1 and 0 <= y <= 1 and b <= x+y <= q
                    for x,y in T), ('box or sum',j))
        require(any(all(l <= x-y <= r for x,y in T) for l,r in [(-a,-b),(b,q)]),
                ('difference',j))
        triangles.append(T)
        masses.append(mass)
    require(len(triangles) == expected and sum(masses) == 1, 'probability')
    return triangles, masses


def check():
    constants()
    T, masses = read(Path(__file__).with_name('triangles.txt'))
    count = 0
    for row,target in equations(T):
        count += 1
        require(sum(u*v for u,v in zip(masses,row)) == target, ('slice',count))
    require(count == 168, 'sample count')
    print('PASS 120 nondegenerate triangles, strictly positive weights summing to one')
    print('PASS 168 exact projection evaluations, 56 intervals including the gap')
    print('PASS total mass 4(m+h) = alpha and cubic root isolation')


if __name__ == '__main__':
    check()
