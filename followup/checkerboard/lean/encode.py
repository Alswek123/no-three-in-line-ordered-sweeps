"""Rewrite the published triangles in integral coordinates. No LP and no test results."""
from itertools import combinations
from math import lcm
from pathlib import Path
import sys

root = Path(__file__).resolve().parent


def norm(v):
    a,b,c = v
    i,j,k,l = a-24*c,306*c-24*b,b-12*c,a-12*b+120*c
    return a*(i*l-j*k)+18*c*(j*c-b*l)+(18*b-216*c)*(b*k-i*c)


def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))


def load(source):
    data = []
    for line in source.read_text(encoding='ascii').splitlines():
        row = list(map(int,line.split()))
        if len(row) != 28 or any(den <= 0 for den in row[3::4]):
            raise ValueError('expected seven field elements')
        values = []
        for i in range(0,28,4):
            x,y,z,d = row[i:i+4]
            values.append(((x+4*y+16*z, y+8*z, z),d))
        data.append(values)
    return data


def scale(entry,den):
    v,d = entry
    if den%d:
        raise ValueError('not divisible')
    return tuple(x*(den//d) for x in v)


def triple(v):
    return '⟨'+', '.join(map(str,v))+'⟩'


def encode(source=root.parent/'exact'/'triangles.txt'):
    data = load(source)
    den = lcm(270,*(r[0][1] for r in data))
    factors = 1
    coords = []
    for row in data:
        uv = [scale(x,90) for x in row[1:]]
        xy = list(zip(uv[::2],uv[1::2]))
        coords.append(xy)
        for i,j in ((1,0),(0,1),(1,1),(1,-1)):
            vs = [tuple(i*a+j*b for a,b in zip(x,y)) for x,y in xy]
            for p,q in combinations(vs,2):
                if p != q:
                    factors = lcm(factors,norm(sub(p,q)))
    den *= factors**3
    out = ['import Cubics','','-- Integral data only. Regenerate with python encode.py.',
           'namespace Board', '', 'def unitMass : Int := '+str(den//270),'']
    for n,(row,vs) in enumerate(zip(data,coords)):
        mass = scale(row[0],den)
        pts = ', '.join('⟨'+triple(x)+', '+triple(y)+'⟩' for x,y in vs)
        out.append('def atom'+str(n)+' : Atom := ⟨'+triple(mass)+', '+pts+'⟩')
    out += ['', 'def atoms : List Atom := [', ',\n'.join(
        '  '+', '.join('atom'+str(j) for j in range(i,min(i+6,len(data))))
        for i in range(0,len(data),6)),']','','end Board','']
    return '\n'.join(out).encode('utf-8')


if __name__ == '__main__':
    path = root/'Data.lean'
    result = encode()
    if '--check' in sys.argv:
        if path.read_bytes() != result:
            raise ValueError('Data.lean differs from the encoded source')
        print('OK: exact source matches Data.lean')
    else:
        path.write_bytes(result)
        print(path.name,len(result),'bytes')
