from algebra import K,a,b,q

zero,one = K(),K(1)
ranges = [(zero,one)], [(zero,one)], [(-a,-b),(b,q)]


def density(knots, t):
    """Density inside a knot span. The first vertex has the doubled weight."""
    (l,i),(m,j),(h,k) = sorted((v,s) for s,v in enumerate(knots))
    if t < l or t > h:
        return zero
    if t > m:
        l,m,h,t,i,k = -h,-m,-l,-t,k,i
    u = (t-l)/(m-l)
    v = (t-l)/(h-l)
    twice = 2-u-v if i == 0 else (u if j == 0 else v)
    return 3*twice*u/(h-l)


def projections(T):
    return [tuple(f(x,y) for x,y in T) for f in
            [lambda x,y:x, lambda x,y:y, lambda x,y:x+y, lambda x,y:x-y]]


def equations(triangles):
    forms = list(map(projections,triangles))
    for r,indices in enumerate([(0,),(1,),(2,3)]):
        ends = {e for pair in ranges[r] for e in pair}
        knots = sorted(ends.union(t for col in forms for j in indices for t in col[j]))
        for low,high in zip(knots,knots[1:]):
            for i in (1,2,3):
                t = low+(high-low)*i/4
                target = int(any(l < t < h for l,h in ranges[r]))
                row = [sum((density(col[j],t) for j in indices),zero) for col in forms]
                yield row,target
