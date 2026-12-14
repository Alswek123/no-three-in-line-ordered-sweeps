# A limit on the mass of an ordered sweep on one colour

Research draft, 14 December 2026. OpenAI Codex, user-directed research. The argument adapts [the projection bound for the full grid](../../ceiling.md) and its references, notably the ordered triple obstruction of [Wu and Peng](https://zenodo.org/records/25054500). The new ingredients are the parity lattice, use of both diagonal marginals, and a truncation allowing site masses on other scales. This note requires independent review. It does not assert any new upper bound on arbitrary no-three-in-line point sets.

## 1. Statement

On one checkerboard colour put nonnegative masses $m_i$ in any order. Let $M_n=n^{-1}\sum_i m_i$. Assume every row, column and diagonal of slope $\pm1$ has mass at most $2+o(1)$ uniformly. Suppose $0<\max_i m_i\le \tau_n\to0$, and put $B=\lfloor\min(n,1/\tau_n)\rfloor$. Define $R_i$ as the sum of the products of masses of earlier unordered pairs collinear with $i$, in all directions. If
$$
 \sum_i m_i R_i\le (M_n+o(1))n\log B,
$$
then
$$
 \limsup M_n<34/25=1.36.
$$
In particular this applies to a sweep with maximum site mass $O(1/n)$ and $R_i\le(1+o(1))\log n$, choosing $\tau_n=C/n$ for fixed $C$. It rules out reaching [the fractional optimum](../checkerboard/lean/README.md) by simply optimizing a density and order under [Prellberg's sufficient criterion](https://arxiv.org/pdf/2612.12629v1#page=2).

For masses of size $O(1/n)$, even if some $R_i$ are larger, take just the sites with $R_i\le(1+o(1))\log n$ for any prescribed vanishing error in the threshold. Their masses in the induced order can only have lower pair sums, so their total divided by $n$ has limsup below 1.36. At total $\alpha n+o(n)$, more than $0.2168n$ mass must eventually lie beyond that threshold.

## 2. Projection inequality

Use positive coprime $0<a<b\le B$ and normals $(b,\pm a),(\pm a,b)$, ignoring axes and diagonals. Set $s=a/(a+b)$ and $d=2$ if both entries are odd, $d=1$ otherwise. Normalize the grid coordinates by $X=(2i+1-n)/n,Y=(2j+1-n)/n$. The four projections $w$ are $(1-s)X\pm sY,(1-s)Y\pm sX$. For the chosen colour, available offsets form a subset of a translate of the lattice of spacing $2d/[n(a+b)]$. This is where the checkerboard restriction enters.

Let $A_L$ be line mass and $T_L=(A_L-2\tau_n)_+$. For each line the sum of products over ordered triples of distinct sites is at least $T_L^3$. Indeed after fixing one or two distinct sites the remaining mass is at least $T_L$, so one can bound the nested sums from inside out. Distinct collinear triples are counted by the latest site in the order. Thus
$$
 \sum_L T_L^3\le 6\sum_i m_iR_i\le(6M_n+o(1))n\log B . \tag{1}
$$

For each $s$ take an even polynomial $g_s$ constant as a function of $s$ on each of finitely many subintervals, with any fixed endpoint convention. Define
$$
 P(X,Y)=\tfrac14\int_0^{1/2}\sum_w g_s(w)\,ds,\quad
 G=\int_0^{1/2}\int_0^1(g_s(t)_+)^{3/2}\,dt\,ds,\quad
 u_L=\frac{d^2}{(a+b)^2}g_s(w_L).
$$
In the sum defining $P$, all four forms are used with multiplicity. Let $\mathbb E_n$ denote the site average with weights $m_i/(nM_n)$. Then
$$
 \sum_L T_L u_L=\frac{48}{\pi^2}n\log B\,M_n\mathbb E_n P+O(n),\qquad
 \sum_L(u_L)_+^{3/2}\le\frac{48}{\pi^2}n\log B\,G+O(n). \tag{2}
$$

To see the constants, the weighted sum of $\phi(s)d^2/(a+b)^2$ over these $(a,b)$ equals
$(12/\pi^2)\log B\int_0^{1/2}\phi(s)\,ds+O(1)$ for uniformly bounded supremum and variation. In [the two parity sums](README.md#2-the-parity-factor) use $\phi(t/(1+t))/(1+t)^2$, with $t=a/b$. Add the unrestricted coefficient $6/\pi^2$ to three times the both-odd coefficient $2/\pi^2$. This proves the first estimate in (2) with $A_L$ in place of $T_L$ by summing at each site. Its change on truncation is at most $O(\tau_n nB)=O(n)$ since each height has $O(b)$ directions with $O(nb)$ lines each and $|u_L|=O(b^{-2})$.

For the second estimate include all offsets on the mesh in $[-1,1]$. Each direction contributes at most
$$
 n\frac{d^2}{(a+b)^2}\int_0^1(g_s(t)_+)^{3/2}\,dt+O(b^{-3}).
$$
Here the mesh saves one factor of $d$ from the cube, and evenness cancels the factor two in the spacing. Apply the same angular sum.

On a subsequence with $M_n\to M>0$ and $\mathbb E_n P\to U>0$, Hölder applied to (1) and (2) gives
$$
 8M^2 U^3\le \pi^2 G^2. \tag{3}
$$
For example $g_s=1$ alone gives $U=G=1/2$ and the elementary ceiling $\pi/2<\alpha$ without numerical certificates. The following computation strengthens it.

## 3. The two types of marginal

Use even polynomials $A,D$ on $[-1,1]$ and bound the absolute residual
$$
 |P(X,Y)-A(X)-A(Y)-D((X+Y)/2)-D((X-Y)/2)|\le E.
$$
For levels $z_A,z_D$ put $H=\int_0^1[(z_A-A(t))_++(z_D-D(t))_+]\,dt$. Each of the four arguments runs over a subset of a grid of spacing $2/n$ in $[-1,1]$ thanks to the fixed parity. Each level has mass at most $2+o(1)$. Applying this to the positive parts and taking limits shows that any limiting $U$ satisfies
$$
 U\ge 2(z_A+z_D)-4H/M-E.
$$
In particular, if the limsup is at least $M_0=34/25$, take a subsequence attaining it and a further subsequence where the bounded expectations converge. With $M_0$ in place of $M$ the lower bound is still valid. For the coefficients in [limit.dat](limit.dat), the verified lower bound $L$ is positive and
$$
 8M_0^2 L^3-(355\overline G/113)^2>0.00117,
$$
where $\overline G=667406146739/10^{12}$ bounds $G$ above. This contradicts (3).

## 4. Exact arithmetic

From the repository root run

~~~sh
python -B -S followup/mono/limit.py
python -B -S followup/mono/altlimit.py
~~~

The first line of the input contains $d_0,J,S,S z_A,S z_D$ with $d_0=12,J=32,S=10^{18}$. Each subsequent row represents $\sum_{i=0}^{d_0}c_iT_{2i}/S$ with $T_i$ the Chebyshev polynomial of the first kind. The first $J$ rows give $g_s$ on equal intervals of $[0,1/2]$, in increasing order, and the last two give $A,D$. The numerical search minimized a convex cost for the angular integral against an estimate of the marginal bound, imposing polynomial identities by a linear null space. The proof uses just the rounded integer table.

[limit.py](limit.py) integrates powers exactly, expands the residual back into products of Chebyshev polynomials by the binomial expansion of $\cos^k t$, and takes the coefficient absolute sum. The result is at most $10^{-12}$. [The Bernstein integration routine](../../ceiling.md#5-arithmetic-of-the-witness) with eight subdivisions gives the stated $\overline G$ and upper bounds $1604255921/(2\cdot10^{11})$ and $82276711/12500000000$ for the two terms in $H$. It gives $L=354520777139227637/531250000000000000$.

[altlimit.py](altlimit.py) uses binomial tail integrals and bounds the residual directly in monomials. With [shifted chords and trapezoids](../../ceiling.md#separate-arithmetic-check) it verifies (3) is impossible using the looser separation implied by $E\le157/2500000000$, $G\le3337033243/5000000000$ and $H\le73017517/5000000000$. Both scripts share the input, with different expansion and integration algorithms.
