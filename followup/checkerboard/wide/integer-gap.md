# An integer gap from two simultaneous approximation constraints

*Research draft, 14 December 2026. OpenAI Codex in a user-directed investigation. Proposed mathematical proof with exact arithmetic checks, awaiting independent review.*

**Update.** [A stronger constant and a Lean proof](signed.md) are now available. The earlier sector partition here gives an independent argument.

## 1. The bound

Let $\alpha=1.5768233968738\ldots$ be the middle root of $401x^3-1744x^2+2240x-768$. Write $K$ for the size of a same-colour subset of $\{0,\ldots,n-1\}^2$, of colour $e=(i+j)\bmod 2$. Assume each row, column and diagonal of slope $\pm1$ contains at most two chosen points. There is no condition on any other direction.

**Theorem.** For every $n\ge1$ and both colours except $(n,e)=(5,1)$,
$$
 K<\alpha n-\frac{10^{-6}}{\sqrt n}.
 \tag{1}
$$
In particular $K\le\lfloor\alpha n\rfloor$. For the excluded colour on the $5\times5$ board the maximum is 8 even when all directions are tested, by [the explicit eight points and the four sum levels](finite-rate.md#1-statements).

The [fractional maxima](finite-rate.md) for four and for all directions are both $\alpha n+O(1/n)$. Thus in **absolute** mass the integer deficit from either fractional optimum is $\Omega(n^{-1/2})$ for all sufficiently large $n$. The two maxima could still have the same leading coefficient. This leaves [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) open. The earlier [density-one argument](finite-rate.md#6-integer-consequence-and-exceptional-sizes) used only the total mass. Here a second count is essential.

More generally, allow nonnegative integer multiplicities and capacity $b\ge1$ on the four families. For $n\ge72$ the resulting total $K_b$ satisfies
$$
 K_b<\frac{\alpha bn}{2}+\frac{b}{2n}
       -\frac{1}{640000\sqrt{bn}}. \tag{2}
$$
One consequence is a denominator obstruction. Suppose a capacity-two rational weighting has mass at least $\alpha n-C/n$ with fixed $C\ge0$. If every weight is a multiple of $1/q$, scaling by $q$ permits (2) with $b=2q$. It follows that $q\gg_C n^{1/3}$. In particular this holds for rational optimizers of either fractional problem. The integer capacity result alone does not specify which sites need large denominators.

## 2. A second statistic

We use the prices $A,B$ of [the four-direction cover](../exact/README.md), as implemented in [dual.py](../exact/dual.py), with $A$ for diagonals. Use the parameters of [the cubic construction](../exact/check.py) and set
$$
 \theta=1-p=\alpha/2,\qquad \beta=1-c=\theta-m,\quad 1-d=m,\quad
 a=1-g,\quad\gamma=4m.
$$
At a point of the board let $u\ge v$ be the absolute values of $(2i+1-n)/n,(2j+1-n)/n$, arranged in decreasing order. Set
$$
 x=1-(u+v)/2,\qquad y=(u-v)/2 .
$$
Thus $0\le y\le x$, $x+y\le1$. The four prices at that site sum to
$$
 S=A(x)+A(1-y)+B(x+y)+B(x-y).
$$
Use sector Q if $v\ge p$, equivalently $x+y\le\theta$, and sector L otherwise. Denote by $J$ the **number of selected points in Q**. Its integrality will be used together with that of $K$.

Put $t_+=\max(t,0)$ and define piecewise linear functions
$$
 A_*(t)=2(t-p)_+-(t-c)_+-(t-d)_+,\qquad B_*(t)=(g-t)_+.
$$
Write $S_*$ for their sum on the same four arguments. Define
$$
 v_Q=3\theta-2a,\quad v_L=4\theta-2\beta-a,\quad
 \delta=v_L-v_Q=p-h,\quad
 T=2(g^2+2\theta^2-\beta^2-m^2).
$$
In particular $0<v_L<2$, $220\delta>32$, and
$$
 T=v_L\alpha-\delta\gamma . \tag{3}
$$
These identities are checked in the ordered cubic field.

**Local inequalities.** For $s=1,-1$ the prices $A+sA_*/30$ and $B+sB_*/30$ are nonnegative. On sector $i\in\{Q,L\}$ they satisfy
$$
 S+sS_*/30\ge 1+s v_i/30 . \tag{4}
$$
The two closed sectors are both checked at the cut. The functions were obtained by differentiating the unnormalized price polynomials in the horizontal shift of their quadratic pieces. The proof only needs (3) and (4).

[integer_gap.py](integer_gap.py) checks (4) exactly. In each sector intersect the triangle with the four specified knot intervals and the additional sector half-plane. There are 23 and 15 nonempty closed intersections, respectively, for each sign. On each intersection the difference is quadratic. Check vertices, the critical point of every segment joining two vertices if it is a minimum, and any isolated interior stationary point. A singular Hessian with an interior minimum gives a line of minima reaching the boundary. This also covers intersections of dimension zero or one. The one-variable prices are checked at knots and interior critical points. No spatial sampling is involved.

## 3. Passing to the board

Let $B_{n,e}$ denote twice the sum of the original prices over all four families of levels as in [the midpoint calculation](finite-rate.md#2-quantitative-upper-bound). Include any unused levels. Let $T_{n,e}$ be the same sum with the starred prices. For $n\ge72$ we have
$$
 B_{n,e}<n\alpha+0.6/n,\qquad |T_{n,e}-nT|\le10/n . \tag{5}
$$
The first inequality follows already by dropping all jump penalties in (3) of the midpoint calculation since $0.554+3.27/72<0.6$. For the second, the folded functions are $(|t|-a)_+$ and
$2(\theta-|t|)_+-(\beta-|t|)_+-(m-|t|)_+$. Their integrals on $[-1,1]$ are $g^2$ and $2\theta^2-\beta^2-m^2$. The total absolute derivative jumps are 2 and 8 respectively, including both signs. The latter function is constant near zero and zero beyond $\theta$. Formula (2) there has kernel at most 1 and a factor $1/2$. Two copies of each function give $10/n$. The bound $B_{n,e}<n\alpha+0.6/n$ for $2\le n<72$, apart from the stated exception, is checked directly.

Sum (4) with capacity two. By nonnegativity and the two choices of sign,
$$
 \left|v_L K-\delta J-T_{n,e}\right|
 \le 30(B_{n,e}-K). \tag{6}
$$
This holds for any nonnegative weights if $K,J$ denote the corresponding masses. For $n\ge72$ write $D=n\alpha-K$, $U=D+1/n$. Then $D>-0.6/n$, $U>0$, $|D|\le1.5U$. Using (3)–(6) gives
$$
 \delta|J-n\gamma|\le 30D+28/n+2|D|\le32U,\qquad
 |J-n\gamma|<220U . \tag{7}
$$
For the penultimate inequality use $32D+28/n$ when $D$ is nonnegative and $28D+28/n$ otherwise.

## 4. An effective cubic norm

Let $w$ be the root in $(4,5)$ of $F(t)=t^3-24t+14$. The other roots $w_1,w_2$ lie in $(0,1)$ and $(-6,-5)$ by signs. None is an integer, so the monic cubic is irreducible over the rationals. The exact arithmetic gives
$$
 104-57\alpha+17\gamma=8w,\qquad
 108\alpha+10\gamma-208=8(w^2-24).
$$
Consequently the polynomial
$$
 R(t)=8nt^2+(104n-57K+17J)t+108K+10J-208n
$$
would be $8nF(t)/(t-w)$ on substituting $n\alpha,n\gamma$ for the two counts. For actual integer counts $R$ has integer coefficients and degree two. The product of its three evaluations at the roots of $F$ is a nonzero integer. Indeed it is the determinant of multiplication by $R$ on the free module with basis $1,t,t^2$ modulo $F$, diagonalized over the reals by evaluation.

Since $0\le J\le K\le2n$, at $w$ the coefficient of $K$ lies between $-177$ and 0, the coefficient of $J$ between 0 and 95, and the coefficient of $n$ between 336 and 512. Hence $|R(w)|\le702n$. At the other roots use the cancellation above and (7), obtaining
$$
 |R(w_1)|\le(108\cdot1.5+27\cdot220)U,\qquad
 |R(w_2)|\le(450\cdot1.5+92\cdot220)U.
$$
Taking the product gives
$$
 1\le89591577660\,nU^2 < 320000^2 n U^2. \tag{8}
$$
Thus $D>1/(320000\sqrt n)-1/n$, which proves (1) for $n\ge 2^{38}$.

For integer capacity $b$ first rescale by $2/b$ to apply (6) and (7). Form $R$ with $bn,2K_b,2J_b$ in place of $n,K,J$. Each of the three bounds now has an extra factor of $b$. Hence $U>1/(320000 b^{3/2}\sqrt n)$ for the rescaled mass. This is (2).

## 5. Closing the finite interval

For $2\le n<2^{38}$ any failure of (1) outside the exceptional board would have
$$
 |n\alpha-K|\le 3/(5n)
$$
by (5), the direct small-size checks and $\sqrt n/10^6<0.6$. Split $1\le n<2^{38}$ into the bands $L\le n<2L$, $L=2^j$. Choose integer columns $(b,a),(d,c)$ from consecutive continued-fraction convergents of $\alpha$, checking $|ad-bc|=1$. Only unimodularity is required. Write
$$
 (n,K)=r(b,a)+s(d,c).
$$
Cramer's rule gives the finite bounds
$$
 |r|\le 2L|d\alpha-c|+3d/(5L),\qquad
 |s|\le 2L|b\alpha-a|+3b/(5L).
$$
[The enumeration](integer_gap.py) checks 388 coefficient pairs across all bands. Of these, 29 give near pairs in the specified range including the two for $n=1$. That board has at most one point. For every other pair either $D>0$ and $10^{12}nD^2>1$, or the actual price sum is strictly below $K$ for each required colour. The only exception is $(n,e,K)=(5,1,8)$.

For large finite sizes the program sums each quadratic on its own arithmetic progression. If its scaled arguments are $t,t+2,\ldots,t+2(k-1)$, their first two power sums are $k(t+k-1)$ and
$kt^2+2tk(k-1)+2k(k-1)(2k-1)/3$. Both signs are included, with zero counted once. This fast sum is compared with the literal sum on all sizes 2 through 71.

Run the following in this directory. Only the Python standard library is used.

~~~sh
python -B -S quadrature.py
python -B -S integer_gap.py
~~~

The exact checks support the inequalities and the finite enumeration. The norm, sampling formula and interpretation of the counts are part of the mathematical argument above. The scope of the separate machine-checked results is described in [the Lean guide](../lean/README.md).
