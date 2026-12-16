# A common limit for fractional and integral four-direction checkerboard packings

**Research draft, 13 December 2026.** Prepared by OpenAI Codex in a user-directed research session. The proofs are proposed for independent scrutiny. No priority or peer review is claimed.

**16 December.** [Two equivalent boards for Conjecture 2](octagon/README.md) · [16 polygons and the obstruction to exact filling](octagon/Polygons.pdf) · [中文说明](octagon/zh.md). The required asymptotic construction with all directions remains open.

[中文证明](proof-zh.md) · [Numerical certificates](certificate.md) · [All slopes and fixed finite lists](all.md)

**Update, 14 December.** See the [Lean proof of Prellberg’s Conjecture 1, from the finite LP through all three limits](lean/README.md), the [direct transfer via prices](lean/bridge.md), the [all-slope witness](wide/README.md), and [higher line capacities for actual points](wide/integer.md). The new witness gives $\lambda_\infty=\lambda=\alpha$ and $P(n,\varepsilon)=\alpha n+O(1)$. A further [bounded construction](wide/solid.md) leads to $P(n,\varepsilon)=\alpha n+O(1/n)$ in the [refined paper argument](wide/finite-rate.md). The one-sided estimate $L\le n\alpha+17/(10n)$ is also [formalized](lean/FiniteRate.lean). The older numerical bounds below remain useful independent checks.

[Integer theorem and denominator obstruction](wide/signed.md) · [Periodic correction](wide/periodic.md) · [Typical denominators](wide/typical.md) · [Finite boards](boards/README.md) · [Bounded gaps](wide/gaps.md) · [Two residues](wide/parity-cut.md)

**[Overview and verification map](results.md)** · [Exhaustive searches at 22 and 23](boards/solver/README.md) · [Rational optimum tables](boards/fractional/README.md) · [One integer line at 40](boards/forty.md)

## 1. Question and answer

[Aujla, Prellberg and Sandhu, §6, p. 17](https://arxiv.org/pdf/2609.12340#page=17) identify convergence of the normalized finite LP values as unknown. We give a proof of convergence with an additive constant in the unnormalized problem. We then show that the same limiting coefficient holds for actual subsets subject to the four line families.

Use [their definitions in §§2 and 5.1](https://arxiv.org/pdf/2609.12340#page=13). On the integer square $\{0,\ldots,n-1\}^2$, keep the sites $p=(x,y)$ with $x+y\equiv\varepsilon\bmod 2$, where $\varepsilon\in\{0,1\}$. The four forms are $x,y,x+y,x-y$. Assign nonnegative weights to sites, with sum at most 2 on each level line of each form.

* $L_{\rm mono}(n,\varepsilon)$ maximizes total weight. There is no separate upper bound of 1 on a site.
* $M_4(n,\varepsilon)$ maximizes the same sum with weights restricted to 0 and 1.

Let $\lambda$ be the supremum of the masses of finite nonnegative Borel measures $\mu$ on $[0,1]^2$ satisfying

$$
 x_*\mu,\ y_*\mu\ \le 2\,dt,\qquad
 (x+y)_*\mu,\ (x-y)_*\mu\ \le dt .
$$

Here $\ell_*\mu(I)=\mu(\ell^{-1}(I))$ for Borel $I$, and $dt$ denotes length on the real line. A pushforward uses the indicated linear form without normalizing its coefficients. Unit density is feasible, and the first projection bounds the total mass by 2.

**Theorem.** For $n\ge4$ and either colour,

$$
 (n-3)\lambda \ \le\ L_{\rm mono}(n,\varepsilon)\ \le\ (n+1)\lambda .
 \tag{1}
$$

Moreover, uniformly in the colour,

$$
 0\le L_{\rm mono}(n,\varepsilon)-M_4(n,\varepsilon)
 = O(n^{300/377}).
 \tag{2}
$$

Thus both ratios tend to $\lambda$, even with colour varying with $n$. The proof of (1) uses no external packing or rounding theorem. The exponent in (2) uses a quantitative hypergraph edge-colouring theorem. Neither conclusion uses the numerical witness.

**Scope and update.** A monochromatic no-three-in-line set with every slope tested is subject to additional constraints. The lower bounds here do not transfer to it. A subsequent [exact construction](exact/README.md) gives a proposed proof that $\lambda$ equals the algebraic upper coefficient of [Prellberg](https://arxiv.org/abs/2605.09215).

**Further results.** The [companion note](all.md) shows that the fractional optimum with every slope tested is $n\lambda_\infty+O(\sqrt n)$. For any fixed finite collection of directions, the liminf of the corresponding integer optimum divided by $n$ is at least $\lambda_\infty$. Our [numerical bounds](certificate.md) give $1.5768198994<\lambda_\infty\le\lambda<1.5768233969$, and $\lambda>1.5768225933$.

## 2. From the grid to the square

Replace each site's weight by that mass distributed as

$$
 p+(U+V,U-V)
$$

for independent uniforms $U,V$ on $[-1/2,1/2]$. The displacement in either coordinate has density $h(s)=\max(1-|s|,0)$. Since $\sum_{j\in\mathbb Z}h(s-j)=1$ and each level has weight at most 2, the first two projected densities are at most 2.

The diagonal displacements are $2U$ and $2V$. Each is uniform on $[-1,1]$. For **both** diagonal forms the integer level numbers all have parity $\varepsilon$. The translates of this interval at spacing 2 tile the line up to endpoints. Hence the two diagonal densities are at most 1 almost everywhere.

The whole measure lies in $[-1,n]^2$. Translate to the origin, divide lengths by $n+1$ and divide mass by $n+1$. This preserves the four density bounds and proves the upper half of (1).

## 3. From the square to either colour

For a vector $v$ write $U_v$ for the probability law of $Tv$ with $T$ uniform on $[-1/2,1/2]$. Set

$$
 a=(1,1),\qquad b=(1,-1),\qquad c=(2,0),\qquad d=(0,2).
$$

Start with any feasible $\mu$ of mass $m$. Fix $r>0$ with $s=n-3-2r>0$. Dilate lengths by $s$, scale mass by $s$ and translate onto $[1+r,n-2-r]^2$. Convolve with the uniform probability on $[-r/2,r/2]^2$, then a smooth probability density compactly supported in $(-r/2,r/2)^2$. Call the resulting smooth density $g_0$.

Every projection bound survives these operations. For dilation this follows from scaling mass and length together. For convolution the projected measure is convolved with a probability, so domination by a constant times length is preserved. Also

$$
 \|g_0\|_\infty\le \frac{2r}{r^2}=\frac2r ,
$$

since the dilated measure of any translated square of side $r$ is at most $2r$ by the first coordinate projection and the second convolution cannot increase the supremum.

Put $f=g_0*U_a*U_b*U_c*U_d$. At every site $p$ of the requested colour on the infinite lattice assign

$$
 z_p=2 f(p).
$$

The four segments together extend each coordinate by at most 2 in either direction. Since $g_0$ is supported strictly inside $[1,n-2]^2$, the support of $f$ lies in $(-1,n)^2$. Only the desired $n$ by $n$ grid can receive nonzero weights.

**Total mass.** The lattice $\Lambda=\mathbb Za+\mathbb Zb$ consists of the even sites and has covolume 2. The law $U_a*U_b$ is uniform on a fundamental parallelogram of area 2. For any coset of $\Lambda$, the parallelograms centred at its sites tile the plane up to null boundaries. Integrating the continuous density $g_0*U_c*U_d$ on these tiles gives exactly

$$
 \sum_p z_p=sm .
$$

**Each line.** For a line of form $\ell$ through a site $p$, the sites of the chosen colour are $p+\mathbb Zv$, with the following choices.

| $\ell$ | $v$ | $\|\nabla\ell\|/\|v\|$ | density cap $B_\ell$ |
| --- | --- | --- | --- |
| $x$ | $d$ | $1/2$ | 2 |
| $y$ | $c$ | $1/2$ | 2 |
| $x+y$ | $b$ | 1 | 1 |
| $x-y$ | $a$ | 1 | 1 |

Let $g$ be the convolution of $g_0$ with the three segments other than $U_v$, so $f=g*U_v$. The pushforward of $g$ under $\ell$ has continuous density $\rho_\ell\le B_\ell$ everywhere. The intervals of length 1 centred at the integers tile the parameter line. Therefore

$$
 \sum_{j\in\mathbb Z} z_{p+jv}
 =2\int_{\mathbb R} g(p+t v)\,dt
 =2\frac{\|\nabla\ell\|}{\|v\|}\rho_\ell(\ell(p))\le2.
$$

The second equality follows by using arclength along the line and distance in the unit normal direction. Lines containing no sites of this colour contribute zero.

We have produced a feasible assignment of mass $(n-3-2r)m$ with $\max_p z_p\le4/r$. Let $r$ decrease to zero and take the supremum over $\mu$ to prove the other half of (1). No absolute continuity of the original square measure was assumed.

## 4. Rounding to distinct sites

Let $D$ be a positive integer with $8D<n-3$. Apply §3 with $r=4D$. Thus $w_p=Dz_p$ lies in $[0,1]$, the total is $D(n-3-8D)m$, and every line has sum at most $2D$.

**Floating variables.** Round the $w_p$ to 0 or 1 without decreasing their total and with final line sums at most $2D+4$. At a step with $q>0$ fractional entries, keep the sum fixed on each line containing at least five of them. There are at most $4q/5$ such equations since every site lies on exactly four tested lines. A nonzero motion of the fractional entries preserving all these sums exists by linear algebra. Choose its sign so the total does not decrease and move until an entry hits 0 or 1. Freeze integral entries forever. Every line retains its original sum until at most four fractional entries remain on it, after which its total can increase by at most 4. The process terminates in at most the number of sites many steps.

**Splitting the capacity.** Make two vertices for each tested line meeting the board, keeping direction labels. On each line partition its rounded selected sites as evenly as possible between its two vertices. A selected site now gives one edge containing its four assigned vertices. This is a 4-uniform hypergraph of maximum degree at most $B=D+2$. Two different sites cannot share two tested lines, so any pair of distinct vertices occurs in at most one edge. There is just one edge per selected site. The number $N$ of vertices is between $4n$ and $12n$ when all lines on the full board are included.

**Edge colouring.** Use [Kang, Kühn, Methuku and Osthus, Corollary 1.6](https://arxiv.org/pdf/2010.04183#page=3) with uniformity 4, maximum degree bound $B$, codegree bound 1, $\gamma=\mu_{\rm exp}=1/2$, and $\eta=1/150$. The admissible upper endpoint for $\eta$ is $2/(4(64+16-8+2))=1/148$. With $D=\lfloor n^{300/377}\rfloor$, the condition $B\ge\exp((\log N)^{1/2})$ holds for all sufficiently large $n$, as does $8D<n-3$. The theorem bounds the number of edge colours by

$$
 B+B^{1-1/4-1/150}=B+B^{223/300}.
$$

A largest colour class is a matching. It uses each of the two vertices of any grid line at most once and therefore represents a set counted by $M_4$. Averaging over colours and taking the supremum over the starting measures gives

$$
 M_4(n,\varepsilon)\ \ge\
 \frac{D(n-3-8D)\lambda}{D+2+(D+2)^{223/300}} .
$$

The loss from $(n+1)\lambda$ is $O(D+nD^{-77/300})=O(n^{300/377})$, as asserted. This argument is asymptotic. It gives no practical threshold for the edge-colouring theorem.

## 5. A finite way to enclose the limit

An exact solution of either finite LP at $n>3$ now encloses the limit in

$$
 \left[\frac{L_{\rm mono}(n,\varepsilon)}{n+1},
       \frac{L_{\rm mono}(n,\varepsilon)}{n-3}\right].
$$

The width is at most $8n/((n+1)(n-3))$ by the row bound. In particular this specifies the real number to arbitrary precision by rational LPs. For a much smaller numerical interval, see the [integer certificate](certificate.md).
