"""Boundary test in the non-prime field F_49. Run beside check.py with Python 3.10+."""

import check

# This control example uses an orbit of the subgroup of order 43 of a
# Singer cycle. All determinants and the absence of a conic are checked.
# Represent a+b*i by the index a+7*b, with i**2 = -1.


class Element:
    def __init__(self,i):
        self.i = i

    def __repr__(self):
        return f'({self.i%7}+{self.i//7}i)'

    def __bool__(self):
        return bool(self.i)

    def __eq__(self,b):
        return self.i==index(b)

    def __add__(self,b):
        return ADD[self.i][index(b)]

    __radd__ = __add__

    def __sub__(self,b):
        return SUB[self.i][index(b)]

    def __rsub__(self,b):
        return SUB[index(b)][self.i]

    def __mul__(self,b):
        return MUL[self.i][index(b)]

    __rmul__ = __mul__

    def __mod__(self,n):
        assert n==7
        return self

    def __pow__(self,k,n=None):
        assert n in (None,7)
        if not self.i:
            assert k>0
            return self
        r = field[1]
        for _ in range(k%48):
            r = r*self
        return r


def index(b):
    return b%7 if isinstance(b,int) else b.i


def table(f):
    return [[field[a%7+7*(b%7)] for a,b in
             (f(i%7,i//7,j%7,j//7) for j in range(49))] for i in range(49)]


field = list(map(Element,range(49)))
ADD = table(lambda a,b,c,d:(a+c,b+d))
SUB = table(lambda a,b,c,d:(a-c,b-d))
MUL = table(lambda a,b,c,d:(a*c-b*d,a*d+b*c))
for a in field[1:]:
    assert a**48==1 and a**-1*a==1


def orbit():
    # T^3 = u with u a noncube, a cubic field extension.
    u = next(a for a in field[1:] if a**16!=1)
    assert all(x**3!=u for x in field)
    def times(v,w):
        a,b,c=v
        d,e,f=w
        return (a*d+u*(b*f+c*e),a*e+b*d+u*c*f,a*f+b*e+c*d)
    one = field[1],field[0],field[0]
    for k in field[1:]:
        v = one
        for _ in range(57):
            v = times(v,(k,field[1],field[0]))
        if v[1] or v[2]:
            break
    A = [one]
    for _ in range(42):
        A.append(times(A[-1],v))
    a,b,c = times(A[-1],v)
    assert a and not b and not c
    return A


if __name__=='__main__':
    check.p, check.q = 7,49
    A = orbit()
    assert not check.is_conic(A)
    assert 7*len(A)>6*(check.q+1)
    result = check.test(A)
    assert result[:2]==(43,16) and result[-1]==-1
    print('PASS F_49, nonconic arc, size d degB degT degJ',*result)
    print('The polynomial identity holds. The prime-field hypothesis is essential.')
