"""Check dense target pairs as well as every line of selected smaller examples."""
from families import arrange, generator, powers, prescribed, projection_counts


def direct(p):
    g = generator(p)
    T = list(powers(p, g, (p-1)//5, 3))
    S = list(powers(p, g, (p-1)//6, 2))
    P = set(projection_counts(p, g, (p-1)//5, 3, 1))
    Q = set(projection_counts(p, g, (p-1)//6, 2, -1))
    for a, b in [(32, 27), (41, 61)]:
        frame = arrange(p, a, b, (T, P, {min(P)}), (S, Q, Q), 7)
        pred = frame.observed_pair()
        counts = frame.direct()
        assert counts == pred
        print('Direct', p, a, b, counts)


def dense(h):
    N = h*h+h+1
    total = 0
    cases = set()
    for i, j in ((2, 2), (3, 53), (46, 49), (97, 68), (93, 11), (95, 95)):
        for shift in (0, 1):
            n, W = i*N//100+shift, j*N//100
            W += (n*h+n % 2-W) % 4
            frame, reverse = prescribed(h, n, W)
            r, s = frame.observed_pair()
            if reverse:
                r = N-r
            if (len(frame.X)+len(frame.T)) % 2:
                s = N-s
            assert (r, s) == (n, W)
            cases.add((reverse, W > N//2, bool(len(frame.X & frame.Y))))
            total += 1
    print('Dense paired constructions', h, total, 'distinct branches', len(cases))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    direct(101)
    direct(137)
    direct(257)
    dense(65537)
    dense(100003)
    print('PASS direct incidence counts, matching conditions and prescribed cardinalities')
