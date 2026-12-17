"""Round marked vertices and their affine densities for the triangle-strip test."""
from cparity import expand_first, coefficients, box, Q, require
from pathlib import Path
from hashlib import sha256
import sys

S, B = 1 << 23, 1 << 16


def make_vertices(path):
    def fixed(q, scale):
        x, y = box(q)
        n = (x+y)*scale//(2*Q)
        require((n-1)*Q <= x*scale <= y*scale <= (n+1)*Q, 'input precision')
        return n

    rows = []
    for tri, weight in expand_first(coefficients(path)):
        (x, y), (p, q), (u, v) = tri
        det = (p-x)*(v-y)-(u-x)*(q-y)
        rate = 6*weight / max(det,-det)
        a, b, c = rate*(q-v)/det, rate*(u-p)/det, rate*(p*v-u*q)/det
        for i, (s, t) in enumerate(tri):
            require(a*s+b*t+c == (rate if i == 0 else 0), 'affine density')
        coords = [fixed(r,S) for pt in tri for r in pt]
        rows.append(' '.join(map(str, coords+[fixed(a,B),fixed(b,B),fixed(c,B)+2])))
    require(len(rows)==1400, 'size')
    return (f'{S} {B} {len(rows)}\n'+'\n'.join(rows)+'\n').encode('ascii')


if __name__=='__main__':
    blob=make_vertices(sys.argv[1])
    Path(sys.argv[2]).write_bytes(blob)
    print(sha256(blob).hexdigest())
