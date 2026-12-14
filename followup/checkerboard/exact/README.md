# The exact four-direction checkerboard coefficient

**A proposed computer-assisted proof of [Prellberg, Conjecture 1](https://arxiv.org/pdf/2605.09215v2#page=9).** OpenAI Codex, 13 December 2026. Research draft produced in a user-directed session, including the mathematical argument and code. No external review or claim of priority. [中文说明](zh.md) · [PDF manuscript](checkerboard.pdf)

**Update, 14 December 2026.** The [Lean development](../lean/README.md) proves Conjecture 1 from the original LP definitions, including the continuous four-price optimum and the transfer to both colours. See also [the direct finite transfer](../lean/bridge.md) and the [133-triangle extension to all slopes](../wide/README.md). The PDF contains the earlier four-direction argument.

## 1. Statement

Keep the sites $i+j\equiv\varepsilon\bmod 2$ of $\{0,\ldots,n-1\}^2$. Let $L(n,\varepsilon)$ maximize total nonnegative weight subject to sum at most two on each row, column and diagonal of slope $1$ or $-1$. There is no separate site cap. Write $M_4$ for the corresponding maximum with weights in $\{0,1\}$.

Let $\alpha$ be the middle real root of

$$
 401z^3-1744z^2+2240z-768=0,\qquad
 1.5768233968738<\alpha<1.5768233968739 .
$$

**Theorem.** For $n\ge4$ and either colour,

$$
 (n-3)\alpha\le L(n,\varepsilon)\le(n+1)\alpha .
$$

Consequently the even, odd-fat and odd-thin LPs have the common limiting ratio $\alpha$ of Conjecture 1. Also $M_4(n,\varepsilon)=\alpha n+O(n^{300/377})$ by the [rounding argument](../README.md). These statements concern four directions. Prellberg's Conjecture 2 tests every slope on actual point sets and remains outside this result.

Let $\lambda$ be the supremum of masses on the unit square with projection densities at most $2,2,1,1$ for $U,V,U+V,U-V$ respectively. We use the [two-sided transfer, §§2–3](../README.md), which gives the displayed finite inequality with $\lambda$ in place of $\alpha$. The bound $\lambda\le\alpha$ follows already from this transfer and [Aujla, Prellberg and Sandhu, Theorem 1.3](https://arxiv.org/pdf/2609.12340v2#page=3). It uses [Prellberg's continuum dual](https://arxiv.org/pdf/2605.09215v2#page=10). Section 7 below includes an exact recheck. The main contribution here is a feasible measure of mass **exactly** $\alpha$.

## 2. Two projections at a time

Write $\mathcal L[I]$ for length restricted to $I$, without normalization. Work in $0\le y\le x,\ x+y\le1$ and seek a measure $\rho$ of mass $\alpha/4$ such that each of the following **sums of two pushforwards** is at most $\mathcal L[0,1]$.

$$
 \mathcal A(\rho)=x_*\rho+(1-y)_*\rho,\qquad
 \mathcal B(\rho)=(x+y)_*\rho+(x-y)_*\rho .
$$

Set $X=x+y$, $Y=x-y$. Map $4\rho$ to $(X/2,Y/2)$ and average over the eight symmetries of the unit square. For either coordinate, the four possible values are $X/2,Y/2,1-X/2,1-Y/2$, each with probability $1/4$. The two halves have density at most 2 by $\mathcal B$. For each of $U+V-1,U-V$ the values are $\pm(1-x),\pm y$, each with probability $1/4$. On either half the density is at most 1 by $\mathcal A$. Endpoints have zero mass. This gives the required square measure.

## 3. Parameters and the split

Let $w$ be the unique root in $(4,5)$ of $w^3-24w+14=0$. Define

$$
 b=(w-4)/6,\quad a=2b^2+3b+1/3,\quad q=-2b^2-b+5/3,
$$

$$
 m=(a+4b+2)^{-1},\quad p=am,\quad h=2bm,
$$

$$
 c=p+m,\quad d=1-m,\quad e=p-bm,\quad f=p+bm,\quad g=p+qm .
$$

Then $0<p<c<d<1$, $0<e<f<g<1$, $d-c=2h$, $f-e=h$, $1-g>2h$, and

$$
 4(m+h)=2-2p=\alpha=(656-40w+68w^2)/1203 .
$$

These identities and inequalities follow by cubic reduction and root isolation. The polynomial in $z$ has sign changes across $(0,1),(1,2),(2,3)$, identifying the middle root. The construction uses the two regions suggested by the quadratic and linear contact pieces of Prellberg's dual.

## 4. The part of mass $m$

We need a probability law on $(T,V)\in[0,1]^2$ with both marginals uniform and

$$
 \operatorname{Law}(T+V)+\operatorname{Law}(T-V)
 =\mathcal L[-a,-b]+\mathcal L[b,q]. \tag{1}
$$

Section 6 proves its existence with a finite rational-algebraic certificate. Give this law mass $m$ and use the map

$$
 x=p+mT,\qquad y=mV .
$$

The smaller projection $x-y$ is nonnegative since $p=ma$, and $x+y\le g$ almost surely. By scaling uniform intervals,

$$
 \mathcal A=\mathcal L[p,c]+\mathcal L[d,1],\qquad
 \mathcal B=\mathcal L[0,e]+\mathcal L[f,g] .
$$

## 5. The part of mass $h$

Choose two unit vectors in $\mathbb R^3$ with dot product $-7/8$. Let $R,S$ be the scalar projections of the **same** uniform point of the unit sphere onto these two vectors. Projection onto a vector of length $r$ is uniform on $[-r,r]$, by the area formula for spherical zones. Thus $R,S$ are each uniform on $[-1,1]$ and

$$
 R+S\sim\operatorname{Unif}[-1/2,1/2],\qquad
 R-S\sim\operatorname{Unif}[-\sqrt{15}/2,\sqrt{15}/2] .
$$

Give this law mass $h$. Define

$$
 x=(1+p)/2+h\min(R,S),\quad 1-y=(1+p)/2+h\max(R,S).
$$

The pooled $\mathcal A$ distribution is $\mathcal L[c,d]$. We have $x-y=p+h(R+S)$, giving $\mathcal L[e,f]$, and $x+y=1-h|R-S|$, giving density $2/\sqrt{15}$ on $[1-h\sqrt{15}/2,1]$. This last interval lies above $g$ and the density is less than one. These formulas also show the point is in the required triangle. The two parts now meet both bounds of §2 and have mass $m+h$. This proves the lower bound subject to (1).

## 6. The finite certificate for (1)

Each line of [triangles.txt](triangles.txt) contains seven field elements, in order

$$
 M,\ T_0,V_0,\ T_1,V_1,\ T_2,V_2 .
$$

Four integers $i,j,k,d$ denote $(i+jw+kw^2)/d$. On the indicated triangle take the uniform **probability** times $3\beta_0$, where $\beta_0$ is the barycentric coordinate of the first vertex. Its integral is one since the mean of $\beta_0$ is $1/3$. Multiply by $M$ and add the 120 measures, allowing overlaps. [check.py](check.py) verifies that every triangle is nondegenerate, all weights are positive and their sum is exactly one.

For a projected coordinate, sort the three vertex values into $l\le r\le s$, retaining the marked vertex. At a test point $l<t<r$ put $u=(t-l)/(r-l)$ and $v=(t-l)/(s-l)$. The uniform area law has cumulative probability $uv$ below $t$, by similar triangles along the two edges. Its density is $2u/(s-l)$. The mean of $2\beta_0$ on the slice is $2-u-v$, $u$, or $v$ according as the marked vertex is first, second, or third in sorted order. The desired density is therefore

$$
 \frac{3u}{s-l}\times
 \begin{cases}2-u-v&\text{first},\\u&\text{second},\\v&\text{third}.\end{cases}
$$

For $r<t<s$ reverse the sign of the projection. This also handles repeated knots by using only nonempty open spans. Nondegeneracy rules out atoms. Each density is piecewise quadratic. [slices.py](slices.py) takes the union of all projected knots and target endpoints for each of the three tests. Three interior evaluations on each of 56 spans prove equality throughout, including zero density in the open gap. The support outside the extreme knots is empty.

**Independent check.** [moments.py](moments.py) uses a separate implementation in the basis $1,w-4,(w-4)^2$ with integer arithmetic and no calls to the slice code. For projected vertex values $v_0,v_1,v_2$, form $z=(v_0,v_0,v_1,v_2)$. Splitting the marked barycentric coordinate in two realizes the law as a linear projection of uniform measure on the standard 3-simplex. Indeed the allowed split has length $\beta_0$. Multinomial expansion and the elementary simplex integral give moment $j$ equal to the complete homogeneous polynomial $H_j(z)$ divided by $\binom{j+3}{3}$. Equivalently,

$$
 \mathbb E[(s-Z)^{-4}]=\prod_{i=0}^3(s-z_i)^{-1}
$$

for large real $s$, by series expansion. Each target interval contributes $((s-r)^{-3}-(s-l)^{-3})/3$ for $[l,r]$. With $K$ distinct vertices and endpoints in the projected coordinate, a common denominator has degree at most $4K$. Agreement of the first $4K$ moments forces the numerator of the difference to vanish by its decay at infinity. This determines the compactly supported measures, by polynomial approximation. The checker scales positions by 90 for integer operations and computes 60, 64 and 112 moments.

## 7. Upper cover and exact arithmetic

[dual.py](dual.py) checks the piecewise quadratic and linear cover of [Prellberg, §4.2](https://arxiv.org/pdf/2605.09215v2#page=10) with a separate minimization routine. It verifies nonnegative continuous prices with

$$
 A(x)+A(1-y)+B(x+y)+B(x-y)\ge1,
 \qquad 4\int_0^1(A+B)=\alpha .
$$

For a square measure, fold by the two midlines and sort the coordinates into $(X/2,Y/2)$ with $X\ge Y$. Set $x=(X+Y)/2,\ y=(X-Y)/2$. The two folded axial projections $X,Y$ together have density at most 4 by the two axial caps. The pair $x,1-y$ is a permutation of $1-|U+V-1|,1-|U-V|$, so their combined density is at most 4 as well. Integrating the cover gives $\lambda\le\alpha$.

There are four pieces per price. The code enumerates all $4^4$ choices for the four arguments and intersects their strips with the folded triangle. It finds 31 nonempty closed cells. Each is bounded, so its vertices occur among intersections of boundary lines. On each cell one checks the vertices, the one-dimensional minima on every segment between vertices, and any isolated stationary point of the quadratic inside. A nonisolated stationary point extends along a line to the boundary with unchanged value. This also covers lower-dimensional cells. The price integrals use exact quadratic quadrature.

[algebra.py](algebra.py) reduces products using $w^3=24w-14$. The cubic has no rational root and is irreducible. Equality is coefficientwise after reduction. Signs use rational bisection in $(4,5)$, where the polynomial increases strictly. Every nonzero element has nonzero value at this embedding, so the sign loop terminates.

## 8. Reproduction

Run in this folder with Python 3.10 or later. All three checks use the standard library only.

~~~sh
python check.py
python moments.py
python dual.py
~~~

**Discovery.** Intersect a grid of mesh $1/5$ with each of the two polygons $0\le T,V\le1$, $b\le T+V\le q$, and $T-V$ in one of the two components of (1). Collect the resulting vertices in each polygon separately. Allow any noncollinear triple within the same polygon, including triangles crossing multiple grid cells, and any of its three marked vertices. A floating-point LP on the projected spline values suggested a support of 120 atoms. Solving the resulting system over the cubic field supplied the stored weights. Only the final certificate and the exact tests are needed for the proof. No LP tolerance enters it.
