"""Exact incidence accounting for active verticals and the prescribed internal weight."""
from collections import Counter
from math import isqrt
from families import arrange, generator, powers, projection_counts, select


def example(h, alpha, beta, gamma, rho):
    """Parameters other than h are percentages. These finite samples choose
    a smaller upward shift for b, then verify every needed size inequality."""
    g = generator(h)
    n = 2*(alpha*h*h//200)
    t, l = beta*h//100, gamma*h//100
    v = t+(h+1)//2
    m = n-t
    # z = (alpha + u^2 - 1/4)/2 + rho, using the actual alpha and u
    D = 2*((200*v*n-100*(n+v*v)+25*h*h-2*rho*h*h)//400)
    lo = n*v-(3*v*v+1)//2
    previous = n*(v-1)-(v-1)-((v-1)**2+1)//2
    assert previous < D < lo and v*v+4 <= n
    rays = {x*x % h for x in powers(h, g, 0, l)}
    multiplicity = projection_counts(h, g, 0, l, -1)
    assert len(rays) == l
    # A degree-four extension allows this many distinct Q_s outside parameters.
    unused = set(range(1, h))-rays-{pow(x, -1, h) for x in powers(h, g, 0, l)}
    assert len(unused) >= t-l

    def weight(loss):
        return (h+1)*m-2*(n//2+D-m*t-t*(t-1)//2+loss)

    assumed = l*h+l*(l-1)
    w0 = weight(assumed)
    a = 2*(m//(2*(h-8*isqrt(h))))
    b = w0//h + 6*isqrt(h)
    b += (m-b) % 2
    overlap = a*b//h
    overlap += ((a*h-m+b)//2-overlap) % 2
    DX = (a*h-m+b-2*overlap)//2
    Xspec = select(h, g, (h-1)//5, a, DX, 1)
    Xoff = Xspec[0]
    # The chosen verticals hit every active chord position and every active ray.
    hits = Counter(x*(1-x) % h for x in Xoff)
    pairs = sum(c for x, c in multiplicity.items() if hits[x] % 2 == 0)
    active_selected = l*b//h
    on_ray = h-len(Xoff)+(a-len(Xoff)) % 2
    loss = 2*((l-active_selected)*(on_ray//2)+active_selected*((on_ray-1)//2)+pairs)
    w = weight(loss)
    assert (w-m*h-m % 2) % 4 == 0
    DY = (b*h+b % 2-w+a-2*overlap)//2
    Yspec = select(h, g, (h-1)//6, b, DY, -1)
    frame = arrange(h, a, b, Xspec, Yspec, overlap, rays, set(multiplicity))
    assert not set(frame.S) & {1}
    assert frame.observed_pair() == (m, w)
    # Recount the vertical incidences one point at a time on each affected fiber.
    # Only the off-pencil intersections and the possible axis point are toggles.
    actual = 0
    slopes = [(pow(x, -1, h), x) for x in frame.T]
    for label in rays:
        toggles = {0} if label in frame.Y else set()
        for slope, x in slopes:
            toggles.symmetric_difference_update({(label*slope+x) % h})
        cardinality = h-len(toggles)+len(frame.X) % 2
        actual += cardinality-cardinality % 2
    picked = set(multiplicity) & frame.X
    for x in frame.T:
        picked.symmetric_difference_update({x*(1-x) % h})
    points = list(powers(h, g, 0, l))
    for i, r in enumerate(points):
        for j in range(i):
            actual += 2*(-r*points[j] % h in picked)
    assert actual == loss
    assert ((h+1)*m-w)//2+m*t+t*(t-1)//2-actual-n//2 == D
    print('h', h, 'q=h^4', h**4, 'n', n, 'gap', v, 'strict bounds', previous, D, lo)
    print('outsiders', t, 'active', l, 'loss', loss, 'inside weight', w)
    print('family sizes', a, b, 'off lengths', len(frame.T), len(frame.S), 'overlap', overlap)
    print('ambient weight', n*h**4-2*D)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions')
    example(65537, 60, 12, 0, 29)
    example(65537, 90, 22, 12, 54)
    print('PASS gap conditions, mixed incidences and exact weight equations')
