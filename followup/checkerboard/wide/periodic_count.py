"""Check strict improvements from the phase test using exact cubic arithmetic."""
from periodic import (K, alpha, gamma, vL, delta, T, j, b, phi, floor_field,
                      require, value, P, Q, linear_A, linear_B, Aknots, Bknots, Z)


def level_sum(n, parity, knots, price, slope):
    c, d = Z, Z
    for i in range(1-n, n):
        if (i-parity)%2:
            continue
        x = K(n-abs(i))/n
        r = next(i for i in range(4) if knots[i] <= x <= knots[i+1])
        c += value(price[r], x)
        d += value(slope[r], x)
    return c*T, d


def exact_cut(n, e):
    rows = [level_sum(n, 1-n, Bknots, Q, linear_B)]*2
    for i in (e, e+1-n):
        rows.append(level_sum(n, i, Aknots, P, linear_A))
    B, deriv = (2*sum(row) for row in zip(*rows))
    k = floor_field(n*alpha)
    return k, B-k*T, phi(k*vL-deriv)-(B-k*T)


def count(upto):
    # Only call the cubic arithmetic when the fast rational enclosure allows a hit.
    den = 10**24
    lo = floor_field(den*alpha)
    require(upto < den//10 and b*b/2 < T/250, "coarse filter")
    found = []
    for n in range(1, upto+1):
        t = n*lo%den
        if 250*t > den and t+n < den:
            continue
        k = floor_field(n*alpha)
        D = n*alpha-k
        r = n*gamma*delta-vL*D
        if phi(r) > T*D+K(4)/(3*n):
            found.append((n, k))
    return found


if __name__ == "__main__":
    require(0 < 4/(3*(T-b*vL)) < K(204)/100, "constant")
    first = count(10**6)
    print("PASS equation (6), number of strict floor improvements up to 1000000", len(first))
    print("First six (side, excluded count)", first[:6])
    for n in (768, 1536, 1907):
        for e in (0, 1):
            k, slack, margin = exact_cut(n, e)
            print("Exact (4)", n, e, "K", k,
                  "ordinary slack * 1e9 floored", floor_field(10**9*slack),
                  "rejection margin * 1e9 floored", floor_field(10**9*margin))
            if n in (1536, 1907):
                require(margin > 0, "rejection")
