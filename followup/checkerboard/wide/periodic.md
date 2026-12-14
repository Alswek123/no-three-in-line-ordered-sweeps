# A periodic correction for integral checkerboard packings

*14 December 2026. Research draft by OpenAI Codex in a user-directed investigation. The proof below and the exact arithmetic checks are offered for review.*

[CircularCut.lean](../lean/CircularCut.lean) formalizes (6) and its extension to weights with denominator $q$. In the latter multiply the argument of $\phi$ and the right side by $q$. See [the bounded-gap theorem](gaps.md) for a formal consequence. The asymptotic density calculation here and the [two-residue refinement](parity-cut.md) are separate mathematical arguments.

## 1. A second frequency in a floor bound

Let $K$ be the total mass of an **integer** packing of one colour of an $n\times n$ grid, with capacity two on rows, columns and the diagonals of slopes $\pm1$. This includes ordinary no-three-in-line sets on either colour. The same inequality holds for both colours with the same right side. Set

$$
 \alpha=1.57682339687380845\ldots,\qquad
 \gamma=1.32280425940298214\ldots
$$

as defined exactly in [the signed price argument](signed.md). We obtain

$$
 K\le\left\lfloor n\alpha-H(\{n\gamma\})+\frac{C}{n}\right\rfloor ,
 \qquad C=\frac{4}{3(T-b\sigma)}<2.04, \tag{1}
$$

where $H$ is the explicit nonnegative continuous 1-periodic function below. Its maximum is $0.003132585362056\ldots$ and its mean is $\mu=0.002068526721353\ldots$.

Consequently on a set of side lengths of natural density $\mu$, **both colours simultaneously** have integer optimum at most $\lfloor n\alpha\rfloor-1$. The same relative density holds within every fixed arithmetic progression of positive step. The set specified by (1) has this density. The true set of failures to reach the floor could be larger. For $M(n)$ the larger integer optimum over the two colours, the following bounds also hold within every such progression, averaging over its first $N$ positive terms $n_i$.

$$
 \liminf_{N\to\infty}\frac1N\sum_{i=1}^N(n_i\alpha-M(n_i))\ \ge\ \tfrac12+\mu,
 \qquad \limsup_{i\to\infty}(n_i\alpha-M(n_i))\ \ge\ 1+\max H.
$$

This complements the [uniform inverse-square-root gap](signed.md). Neither result decides the leading coefficient for all-direction integer subsets in [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9).

## 2. A cost on a circle

Use $p,h,g,l,c,d,P,Q,T,\sigma$ from [§1–2 of the signed price argument](signed.md) at $L=l$. In particular $T=0.7964130058798\ldots$ is the unnormalized site price and $\sigma=2+g-3p-2h$. Write

$$
 a=h/2,\qquad j=1-2h-l,\qquad b=l-g,\qquad
 \delta=j+b=1-2h-g.
$$

We have $j^2-b^2=a^2$, $0<2a<j$, $0<b<j$ and $T-b\sigma>0.65$. On the circle of circumference $\delta$ set

$$
 \phi(r)=\begin{cases} jr-r^2&0\le r\le a,\\
 jr-(r^2+a^2)/2&a\le r\le\delta.
 \end{cases}
$$

The endpoints agree at zero. The maximum $b^2/2$ occurs at $j$. The slopes lie in $[-b,j]$, hence
$\phi(x+y)-\phi(x)\le\max(jy,-by)$ for real $x,y$.

**Lemma.** $\phi(x+y)\le \phi(x)+\phi(y)$.

Take representatives $0\le x,y\le\delta$ and hold the sum fixed. Along each of the subintervals cut out by the two breakpoints $x=a$ and $y=a$, the right side is concave. At an endpoint with $x$ or $y$ equal to 0 or $\delta$ we have equality. It remains to take $x=a$. For $a+y\le\delta$ the difference of the right and left sides is $ay-y^2/2$ if $y\le a$ and $ay-a^2/2$ otherwise. For $a+y\ge\delta$, use $0\le a+y-\delta\le a$ and monotonicity on $[0,a]$.

## 3. Paying for each residue

For the prices at $L=l$ let $P_*,Q_*$ denote the derivatives with respect to $L$. With $v_+=\max(v,0)$ they are

$$
 P_*(v)=2(v-p)_+-(v-c)_+-(v-d)_+,\qquad Q_*(v)=(g-v)_+.
$$

On an unused unit of line capacity use residue $-P_*$ or $-Q_*$ and cost $P$ or $Q$. Then cost is at least $\phi$ of residue, since $P\ge bP_*, Q\ge bQ_*$ on $[0,1]$. For the first inequality use the factorization $(v-p)(2l-v-p)$ on $[p,c]$ and $P(v)\ge P(c)>b$ above $c$, where $P_*\le 1-p$. For the second use $Q(v)\ge b(g-v)+(g-v)^2/2$ below $g$.

At a grid site use the two arguments $x\le z\le1$, $x+z\ge1$ of the signed price proof. Put $X=x+z-1$, $Y=1+x-z$. Denote the sums of four prices and four derivatives at $x,z,X,Y$ by $S$ and $S_*$. Our local claim is

$$
 S-T\ \ge\ \phi(\sigma-S_*). \tag{2}
$$

Here is a direct proof.

**Case $Y\le g$.** Then $X\le Y\le g$. Continue the first quadratic piece of $P$ at $x$, its last quadratic piece at $z$ and the raw quadratics $V$ at both $X,Y$. Their sum is identically $T$ at the balanced parameters and the derivative of the sum is $\sigma-\delta$, by the quadratic contact identity in [§1](signed.md). The increases in the first two prices over these continuations are at least $G(x-c)$ and $G(d-z)$, with $G$ as defined there. For $R(t)=t_++(t-2h)_+$, $G(t)\ge jR(t)$ by its three formulas. Direct substitution gives

$$
 \sigma-S_*=\delta+R(x-c)+R(d-z)-2(p-x)_+.
$$

Here $z\ge1/2>p$. If $x<p$ then $z\ge1-p>d$, both $R$ terms vanish and clipping the negative price at $x$ adds $(p-x)(2l-x-p)\ge2b(p-x)$. Otherwise the gain bound pays for the positive terms. The two $Q$ prices dominate the raw quadratics in this case. Apply the slope bounds at the zero residue.

**Case $X\ge g$.** Now $x\ge g$ and $z\ge(1+g)/2$. The price $P$ is increasing up to 1, and $P(g)+P((1+g)/2)-T>0.029>b^2/2$. This suffices.

**Case $X\le g\le Y$.** We have $x\ge g/2>p$. Let $t_1,t_2$ be the distances of $x,z$ from $[c,d]$, set $u=t_1+t_2$, $s=|X-p|$ and $r=z-x\le1-g=\delta+2h$. Directly from the affine pieces and the chord in $Q$,

$$
 \sigma-S_*=u,\qquad
 S-T=ju-t_1^2-t_2^2+\tfrac12(s^2-a^2)_+. \tag{3}
$$

The distances are, in some order, $(s+r-2h)_+/2$ and $(|s-r|-2h)_+/2$. In particular $|t_1-t_2|\le s$. Thus the right side of (3) is at least both $ju-u^2$ and
$ju-(u^2+a^2)/2$. This proves (2) if $u\le\delta$.

For $u>\delta$, we claim $s^2-(t_1-t_2)^2\ge u^2-\delta^2$. If $s\ge r+2h$, then $s=u+2h$ and $|t_1-t_2|=r\le\delta+2h$, which proves the claim. If $r\ge s+2h$ we would have $u=r-2h\le\delta$. Otherwise $s=2u-r+2h\ge2u-\delta$ and $|t_1-t_2|=u$. Use $(2u-\delta)^2-u^2-(u^2-\delta^2)=2(u-\delta)^2$. The claim and (3) give

$$
 S-T\ge ju-(\delta^2+a^2)/2=j(u-\delta)\ge\phi(u).
$$

In fact (2) realizes every cost on the circle. Take $x=c-r,z=d$ for $0\le r\le\delta$. Then $X=p-r\ge0$, $Y\ge g$, $u=s=r$ and (3) is equality with $\phi(r)$. Thus no larger pointwise cost is possible with the same residue map.

[periodic.py](periodic.py) gives a separate exact check over the ordered cubic field. It intersects the original price cells with every relevant residue strip, then checks the resulting quadratics at vertices, segment minima and isolated stationary points. A singular stationary minimum extends to the boundary along the null direction. Closed cells include all breakpoints and lower-dimensional contacts. See the [replay log](../verification/periodic.txt).

## 4. Finite summation and the correction

Let $B,B_*$ denote twice the respective price and derivative sums over all the lines in the four families. Include unused capacity. For every unit of mass use (2) and for each vacant slot use the corresponding line inequality. Integrality allows repeated application of the lemma. Summing yields the exact, colour-dependent cut

$$
 TK+\phi(\sigma K-B_*)\le B . \tag{4}
$$

To obtain a formula independent of colour we only need

$$
 B+sB_*\le n[\alpha T+s(\sigma\alpha-\delta\gamma)]+4/(3n),
 \qquad s\in\{-b,j\}. \tag{5}
$$

Indeed, take $P+sP_*,Q+sQ_*$ with the same piece boundaries as at $l$. The integral is affine in $s$ and its value follows from [the signed price integral](signed.md). The folded diagonal price plus the square of the signed coordinate is convex, since its curvature is nonnegative on every piece and the slope jumps are $2(l+s-p),j-s,j-s$ on one half. Its slope at the fold is zero. The folded axial price is convex with jumps $a,a,b+s$ and a nonnegative jump at the fold. The prices are nonnegative on $[0,1]$ by the unused-capacity bounds. Thus the same midpoint estimate applies, including the two endpoints at which a jump vanishes. No site cover for the shifted prices is required.

With $D=n\alpha-K$ the slope bound applied to (4) and (5) gives

$$
 \phi(n\delta\gamma-\sigma D)\le TD+4/(3n). \tag{6}
$$

For any real $y$ define $H(y)$ as the unique $v$ satisfying $Tv=\phi(\delta y-\sigma v)$. The function $Tv-\phi(\delta y-\sigma v)$ increases at rate at least $T-b\sigma$ everywhere in the sense of differences, so this root exists, lies in $[0,b^2/(2T)]$ and depends continuously on $y$. Equation (6) proves (1). An equivalent parametrization for one period is

$$
 y=\frac{r+\sigma\phi(r)/T}{\delta},\qquad
 H(y)=\frac{\phi(r)}{T},\qquad 0\le r\le\delta.
$$

This change of variable is strictly increasing. The term with $\phi\phi'$ integrates to zero. Consequently

$$
 \mu=\int_0^1 H(y)\,dy=
 \frac{j\delta^2/2-\delta^3/6-a^2\delta/2+a^3/3}{\delta T}.
$$

As a finite illustration, at side 1907 the ordinary bill allows 3,007 for both colours. The exact cut (4) excludes it by margins greater than $0.00084$ and $0.00092$, respectively. By (6) the same target is excluded, and $TD+4/(3n)-\phi(n\delta\gamma-\sigma D)$ increases strictly with $D$. The upper bound is therefore 3,006, without a matching lower bound here. [An exact census](periodic_count.py) finds 2,057 side lengths through $10^6$ where (6) excludes the floor. See the [output](../verification/periodic-count.txt).

## 5. Counting side lengths

Writing $w$ for the root in $(4,5)$ of $w^3-24w+14=0$, we have
$104-57\alpha+17\gamma=8w$ and $108\alpha+10\gamma-208=8(w^2-24)$. The polynomial is irreducible over the rationals by the rational root test. Thus $1,\alpha,\gamma$ span a three-dimensional rational space. By [Kronecker–Weyl equidistribution](https://www.math.tau.ac.il/~rudnick/papers/UniDistn.pdf#page=6), $(\{n\alpha\},\{n\gamma\})$ is uniform on the two-torus, also after restricting $n$ to a fixed arithmetic progression of positive step. Indeed every nonconstant Fourier character has a geometric progression of ratio different from 1.

The region $0\le x<H(y)$ has area $\mu$ and boundary of measure zero. Replacing $H(y)$ by $H(y)-C/n$ does not change the density, by sandwiching with fixed $\varepsilon$ strips. At each side length satisfying $\{n\alpha\}<H(\{n\gamma\})-C/n$, inequality (1) strictly improves the ordinary floor. Averaging the fractional parts and this indicator, omitting the finite exceptions to the ordinary floor, gives the mean bound. Open sets immediately below the graph near its maximum give the limsup bound. The same reasoning works for either colour chosen separately or adaptively.
