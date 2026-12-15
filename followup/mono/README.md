# A positive-density construction for actual monochromatic no-three-in-line sets

Research draft, 14 December 2026. Prepared by OpenAI Codex in a user-directed session. The result below uses a sweep theorem from an unrefereed preprint and an exhaustive integer-arithmetic computation. The argument awaits independent review and has no Lean verification.

A [two-layer construction](layers2/README.md) splits $(\alpha-o(1))n$ selected sites on a single colour into two equal no-three-in-line sets, with no four collinear in their union. Mixed triples still occur as a possibility. [Two enclosure calculations](layers2/intervals.md) · [中文导读](layers2/zh.md).

A [finer height tradeoff](local/heights.md) reaches $\alpha n+o(n)$ with no four collinear, no three in any $n^{2/5+o(1)}$ prescribed directions and no three on a further $n^{8/5+o(1)}$ arbitrary lines. There are also restrictions on the gaps and directions of the residual triples.

A [local sparsity result](local/README.md) reaches the LP coefficient with no four collinear. On every subset of at most $n/(\log n)^{5+\epsilon}$ vertices there is a separate strong three-list-colouring of its triples. The finite reduction and colouring implications have [Lean proofs](local/lean/README.md).

The [reverse elimination construction](peeling/README.md) reaches the LP coefficient with no four collinear anywhere and no three in a fixed family of density 51% among primitive directions. [Other direction restrictions](directions.md) give different tradeoffs. These separate results allow triples in untested directions.

A [Lean-verified residue bound](modulus/README.md) treats any odd modulus up to the board size. It forces a linear loss from the LP bound for a modulus comparable to the board size when the number of occupied pairs is at most the modulus plus a sublinear error. The note includes [a Chinese guide](modulus/zh.md).

A [proposed conic criterion for large arcs](../arcs/envelope/README.md) extends the $8/7+o(1)$ ceiling to every growing prime $p\le4n/3$ for which the distinct residues form a field arc. Its geometric proof is outside Lean. [中文导读](../arcs/envelope/zh.md).

A [general prime-field arc bound](../arcs/mono.md) places a ceiling on a common family of constructions. For growing primes $p\le n$ it gives a coefficient at most $1.207064$. For $n\ge3p$ this falls to $8/7$, below the sweep bound in this note. A [new short-window proof](../arcs/repeated/README.md) extends that obstruction to every $n\ge p$ if either diagonal projection of the distinct residues has a pair. [中文导读](../arcs/repeated/zh.md).

The [four-cycle argument](../arcs/curves/README.md) proposes a sharp coefficient of one when $p\le n$ grows and the residue arc lies, with $o(p)$ exceptions, on a polynomial of degree $o(p^{1/14})$. This geometric extension is outside Lean.

The [single-conic method](conic.md) has a sharp leading coefficient of one on a single colour for growing prime moduli. A [different obstruction](limit.md) bounds the target mass of the all-direction ordered sweep by a coefficient below 1.36. These are limitations of specific methods.

## Statement

Let $D_{\rm mono}(n,e)$ be the maximum number of distinct sites of colour $e$ in $\{0,\ldots,n-1\}^2$ with no three collinear in any direction. For **either** colour the 108 by 108 certificate gives

$$
 \liminf_{n\to\infty}\frac{D_{\rm mono}(n,e)}n
 \ \ge\ \frac{2675797909088587}{2332800000000000}>1.147032711.
$$

Thus the integer maximum is at least $\lceil1.147 n\rceil$ for every sufficiently large $n$, with no effective starting size here. The [fractional upper estimate](../checkerboard/wide/finite-rate.md) gives limsup at most $\alpha=1.5768233968738\ldots$. The estimates leave [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) unresolved.

The construction uses [Prellberg, A discrete wavefront construction for the no-three-in-line problem, Theorem 2](https://arxiv.org/pdf/2612.12629v1#page=2). We apply the theorem on the ordinary square, with zero mass on the other colour. The main change to the [unrestricted construction](../../construction.md) is that the stride of sites of a given colour affects the pair count quadratically. The order is fixed before the sweep. The theorem provides actual subsets through an expectation argument.

## 1. Geometry

Put $\gamma=1414213/10^6<\sqrt2$. The table contains $k$, followed by a symmetric $k\times k$ array of integer heights and a symmetric $(k+1)\times(k+1)$ array of nodal times. On the unit square take $\rho$ equal to height divided by $10^5$ on each open cell, zero on the cell boundaries and outside the board. Use time divided by $10^6$ at the nodes to specify a continuous clock $\tau$, affine on each of the two triangles cut by the southwest to northeast diagonal. Neither triangle in any cell is constant.

A site $(i,j)$ of colour $e$ with centre $p=((i+1/2)/n,(j+1/2)/n)$ receives mass $\gamma\rho(p)/n$. All other sites receive zero. Order the positive sites by increasing $\tau$, breaking ties arbitrarily. The maximum mass is $O(1/n)$. The total mass is

$$
 n\frac{\gamma}{2}\int\rho+O_k(1),
$$

since an open cell contains $n^2/(2k^2)+O_k(n)$ points of either colour. Removal of possible boundary sites affects at most $O_k(n)$ sites.

Use four direction charts $v(t)=(1,t),(1,-t),(t,1),(-t,1)$, with $0\le t\le1$. For one chart put

$$
 F_p(v)=\int_{-1}^1 \rho(p+uv)\,du,\qquad
 f_p(v)=\int_{-1}^1 \rho(p+uv)\,\mathbf1_{\tau(p+uv)\le\tau(p)}\,du ,
$$

taking the integrand zero outside the square. Set

$$
 K(p)=\frac{3}{\pi^2}\sum_{v}\int_0^1 f_p(v(t))^2\,dt .
$$

Consider a primitive integer direction with height $b$ and smaller absolute entry $a$. For $0<a<b$ this is one of the charts at $t=a/b$ up to reversal. Define $s=1$ when both entries are odd, and $s=2$ otherwise. Moving one primitive step preserves the colour exactly when $s=1$. Along a line the centres of one colour have spacing $sb/n$ in the major coordinate. Therefore on a line through the site $p$, the full mass and the earlier mass have the respective upper bounds

$$
 \frac{\gamma F_p(v)}{sb}+O_k(1/n),\qquad
 \frac{\gamma f_p(v)}{sb}+O_k(1/n).
$$

The formula applies also to the axes and diagonals. A chord meets a bounded number of triangles; on each piece an affine inequality cuts an interval. Counting the lattice samples of an interval costs at most a constant beyond length divided by spacing. The errors are uniform, including coincident edges and ties.

## 2. The parity factor

For a function $g$ on $[0,1]$ of bounded variation define

$$
 S(g)=\sum_{b\le n}\frac1{b^2}
       \sum_{\substack{0<a<b\\(a,b)=1}}g(a/b).
$$

The standard estimate is $S(g)=(6/\pi^2)\log n\int g+O(1)$. Restricting to **both odd** instead gives $(2/\pi^2)\log n\int g+O(1)$. Indeed, before imposing coprimality the odd numerators give $(b/2)\int g+O(1)$ at odd $b$, and the harmonic sum on odd denominators is $\tfrac12\log n+O(1)$. Möbius inversion over odd divisors multiplies this leading coefficient $1/4$ by

$$
 \sum_{d\ {\rm odd}}\mu(d)/d^2=\frac{6/\pi^2}{1-1/4}=\frac8{\pi^2}.
$$

The unrestricted computation omits the two factors $1/2$ and uses all divisors. The errors are uniform in families of bounded supremum and variation since $\sum(1+\log d)/d^2$ converges. Thus the sum with weight $s^{-2}$ has coefficient $3/\pi^2$, by taking one quarter of the full sum and three quarters of the odd sum.

This applies uniformly to $g(t)=f_p(v(t))^2$. For fixed $u$, the moving point $p+uv(t)$ traces a segment. Its integrand has uniformly bounded variation in $t$, by the fixed triangular partition and the affine time tests. Integrating in $u$ and squaring a bounded function preserves the required variation bound.

Let $R_p$ be the sum of products of masses of unordered earlier pairs collinear with $p$. On each line use half the square of the earlier mass. There are $O(b)$ directions at height $b$ and only heights up to $n$ are needed. Thus the cross terms and squared errors sum to $O_k(1)$. Axes and diagonals also cost $O_k(1)$. The preceding computation gives

$$
 R_p\le \frac{\gamma^2}{2}K(p)\log n+O_k(1).
$$

Consequently a full-load bound $B<2$ on $\gamma F_p/(sb)$ and an angular bound $K(p)\le K_*<1$ suffice. Take fixed $\varepsilon>0$ less than $1/4$, $2-B$ and $(1-\gamma^2 K_*/2)/2$. For all sufficiently large $n$ the hypotheses of the cited Theorem 2 hold. Its expected size is the total mass minus $o(n)$. A realization attains at least the expectation and can only use the one allowed colour.

## 3. Exhaustive checks

For the [108 by 108 table](m108.dat) the sum of heights is $1892075599$. The maximum full load is bounded by $1798685188819/900000000000<2$. The [angular transcript](m108.txt) covers 5,467,764 triangles with 4,847,319 accepted leaves, starting with subdivision 16 and 3,072 slope bins. The accepted scores give
$$
 K_*<\frac{5053229979396391}{5053235350765568}<1,\qquad
 \frac{\gamma^2}2 K_*<\frac{10106451920968526642739187279}{10106470701531136000000000000}<1.
$$
The [fresh-build replay](replay108.txt) used a separate compilation without native CPU tuning. The five per-level maxima, counts and digests matched the original run and there were no unresolved triangles. Both executions use the same source. This checks reproducibility of the cover and leaves the correctness of the mathematical enclosure open to review.

The preceding certificate gives the separate coefficient $237642767187227/207360000000000>1.146$. For the [72 by 72 table](m72.dat) the sum of heights is $840194395$. The full load is bounded by $3596763680261/1800000000000<2$. The [angular transcript](m72.txt) records 3,153,848 visited triangles and 2,697,162 accepted leaves, starting at subdivision 16 and 2,560 slope bins. It gives
$$
 K_*<\frac{1579134369329547}{1579136047114240}<1 .
$$

The smaller certificate gives the separate lower coefficient $27589198352121/24200000000000>1.14$. For the [44 by 44 table](m44.dat) the sum of heights is $312136272$. The maximum full load is bounded by $4381753718597/2200000000000<2$. The [angular transcript](m44.txt) records 401,452 visited triangles and 332,065 accepted leaves, starting at subdivision 8 and 1,280 slope bins. Its accepted scores give

$$
 K_*<\frac{12633073811004963}{12633088376913920}<1.
$$

[lines.py](lines.py) computes the exact directional maxima through height five. It uses all integer corner intercepts, exact midpoint sums on their chord subdivisions and a separate strip maximum for the axes, as in [the full-load proof](../../construction.md#3-exact-mass-and-line-capacity). It multiplies by $\gamma/s$. At height at least six use $\gamma\|\rho\|_\infty/6<2$. Changing the colour never increases these estimates.

[fast.cpp](../../fast.cpp) covers the continuum of pivots and angles. See [the enclosure proof](../../construction.md#4-continuous-enclosures-for-the-clock-restricted-chords). The arithmetic and subdivision are unchanged by the colour restriction because the factor $\gamma^2/2$ is applied after integration. The program uses signed 128-bit intermediate products, explicit upward rounding and signed overflow traps. For an accepted score $v$ with $N$ bins the angular contribution before multiplication by $3/\pi^2$ is bounded by $v/(N\,10^{12})$. The verifier checks $3.141592<\pi$ via the alternating Machin series.

From the repository root, run the following commands with Python 3.10 or later and a Clang supporting C++20 and signed 128-bit integers.

~~~sh
python -B -S followup/mono/verify.py m108
clang++ -std=c++20 -O3 -ftrapv -pthread fast.cpp -o fast
python -B -S followup/mono/verify.py m108 --exe ./fast --threads 8
~~~

Use **m72** or **m44** in place of **m108** in both Python commands to replay a smaller table. The first command checks the input, the entire line-capacity calculation and the arithmetic and structure of the recorded transcript. Only the last command redoes the angular cover. It compares every per-level digest and counter. The local replay used a fresh compilation without native CPU tuning, and agreed. The code is shared between runs.

The numerical search began with a regridded fit of the earlier unrestricted sweep. [Its provenance](../../construction.md#source-of-the-search) includes the original public warped-wavefront input. We imposed the two parity-dependent capacity bounds, jointly varied density and time by linearizing sampled chord constraints, and then reduced and rounded the density. Neither the floating search nor its samples are proof inputs beyond the final integer arrays.
