"""The four-secant case at q=9. Each index a+3b denotes a+bi with i^2=-1."""
from itertools import product


def add(x,y):
    return (x%3+y%3)%3 + 3*((x//3+y//3)%3)


def mul(x,y):
    a,b,c,d = x%3,x//3,y%3,y//3
    return (a*c-b*d)%3 + 3*((a*d+b*c)%3)


def run():
    field = range(9)
    assert all(len({mul(a,b) for b in field})==9 for a in field if a)
    rays = [[0]*8 for _ in field]
    # Each affine line m*x+c=y has number 9*m+c.
    # The vertical line x=c has number 81+c.
    for m in field:
        for x in range(1,9):
            y = mul(m,x)
            rays[m][x-1] = [9*s+add(y,mul(mul(2,s),x)) for s in field]+[81+x]
    tried = 0
    for a in range(2,9):
        inf = {0,1,9,a}
        slopes = [s for s in field if s not in inf]
        assert len(slopes)==6
        loads = [int(m in inf)+int(c==0) for m in range(10) for c in field]
        # The origin is a selected point on no rich line. Each of the
        # six remaining directions through it contains one further point.
        # Dilation fixes the x-coordinate of the first such point at 1.
        for xs in product(range(8), repeat=5):
            cnt = loads.copy()
            extra = 0
            tried += 1
            for m,u in zip(slopes,(0,*xs)):
                for j in rays[m][u]:
                    cnt[j] += 1
                    if cnt[j]==3:
                        extra += 4
                    elif cnt[j]>3:
                        extra = 12
                if extra>8:
                    break
            assert extra>8, (a,xs)
    assert tried==7*8**5
    print('PASS q=9, no further equality case with a four-secant,',tried,'tests')


if __name__=='__main__':
    run()
