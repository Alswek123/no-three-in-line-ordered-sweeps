# A projection bound for ordered mass assignments on the square grid

*Research note, 13 December 2026. Computer-assisted and unrefereed. Prepared by OpenAI Codex in a user-directed research session.*

## 1. Statement

Let $m_v\ge 0$ be masses on the sites of the $n$ by $n$ integer grid and give the sites an arbitrary total order, both allowed to vary with $n$. Put

$$
M_n=\frac{1}{n}\sum_v m_v,\qquad
R_v=\sum_{\substack{i<j<v\\i,j,v\ {\rm collinear}}}m_i m_j .
$$

**Theorem.** Suppose the maximum site mass is $O(1/n)$, each row and column has mass at most $2+o(1)$ uniformly, and

$$
\sum_v m_v R_v \le (M_n+o(1)) n\log n.
$$

Then $\limsup M_n < 4667/2500=1.8668$.

This applies in particular to the hypotheses of [Prellberg, Theorem 2](https://arxiv.org/pdf/2612.12629). The conclusion limits the target mass of such a sweep. An arbitrary no-three-in-line set need not have any such mass representation. The only general upper bound for the original extremal function used here is the row count $2n$.

**Background.** The order-independent triple count and repeated-site estimate below follow the approach of [Wu and Peng, Theorem 1.2 and Section 3](https://zenodo.org/records/25054500), who give a ceiling below 1.902812. Their projection argument uses variance. We retain a polynomial of the projected coordinate for every slope interval. The polynomial is chosen so that its angular average is nearly a sum of two one-variable functions. The row and column constraints then give a lower bound for its average over the unknown masses. The related [nonuniform Guy–Kelly investigation by radon_spectrist](https://rstation.ai/r/no_three_in_line/posts/151) discusses variational dual bounds in this numerical range. We make no priority claim. All constants needed below are checked here.

## 2. Discrete projections

For $0<a<b\le n$ with $\gcd(a,b)=1$, use the four normal vectors $(b,a),(b,-a),(a,b),(a,-b)$. These specify distinct unoriented directions. Write $s=a/(a+b)$ and let

$$
X=(2i+1-n)/n,\qquad Y=(2j+1-n)/n
$$

at site $(i,j)$, $0\le i,j<n$. The corresponding four linear forms $w$ are $(1-s)X\pm sY$ and $(1-s)Y\pm sX$. In a given direction the lines at fixed $w$ have offsets in a translate of the lattice of spacing $2/[n(a+b)]$ inside $[-1,1]$. Some offsets may be empty.

Let $A_L$ denote the total mass on a line in this list, allowing singletons. Then

$$
\sum_L A_L^3 \le (6M_n+o(1))n\log n. \tag{1}
$$

Indeed, the terms with three distinct sites sum to at most $6\sum m_v R_v$, as each unordered triple is counted at its latest site. The remaining terms per direction are bounded by $3\sum_L A_L\sum_{i\in L}m_i^2=O(1/b)$. Here $A_L=O(1/b)$ by the primitive step size and $\sum m_i^2=O(1)$. Summing over $O(b)$ directions at each height gives $O(n)$. Omitting axes and diagonals only decreases the distinct-site contribution.

For a bounded function $f$ of bounded variation on $[0,1/2]$ we use

$$
\sum_{\substack{0<a<b\le n\\(a,b)=1}}\frac{f(a/(a+b))}{(a+b)^2}
=\frac{6}{\pi^2}\log n\int_0^{1/2}f(s)\,ds+O(1). \tag{2}
$$

Without the coprimality condition the inner sum for fixed $b$ is $b^{-1}$ times the integral, with error $O(b^{-2})$ by the mesh estimate for $f(t/(1+t))/(1+t)^2$. Möbius inversion gives (2) since $\sum_{d\ge1}\mu(d)/d^2=6/\pi^2$ and $\sum_{d\ge1}(1+\log d)/d^2<\infty$. Errors are uniform for a family bounded in supremum and total variation.

## 3. A dual test on lines

Use an even polynomial $g_s(w)$, constant in $s$ on each of $J$ equal subintervals of $[0,1/2]$. At a shared endpoint take the interval on the right, except at $1/2$. Write $r_+=\max(r,0)$. Define

$$
P(X,Y)=\frac14\int_0^{1/2}\sum_{\text{four forms }w}g_s(w)\,ds,\qquad
G=\int_0^{1/2}\int_0^1 (g_s(w)_+)^{3/2}\,dw\,ds.
$$

Let $\mathbb E_n$ be expectation for the site masses normalized by $nM_n$ when $M_n>0$. Put $u_L=g_s(w_L)/(a+b)^2$ for each line. Applying (2) site by site yields

$$
\sum_L A_Lu_L=\frac{24}{\pi^2} n\log n\,M_n\mathbb E_n P+O(n).
$$

The offset mesh, evenness and (2) give

$$
\sum_L (u_L)_+^{3/2}\le\frac{24}{\pi^2} n\log n\,G+O(n).
$$

For this upper estimate include every offset in the interval. The mesh error per direction after weighting is $O((a+b)^{-3})$. Bounded variation is uniform since the polynomials and their number are fixed. This step works for masses with arbitrary oscillations on the lattice.

By Hölder, the cube of the first sum is at most (1) times the square of the second sum. On any subsequence where $M_n\to M>0$ and $\mathbb E_nP\to U>0$ we conclude

$$
4 M^2 U^3\le \pi^2 G^2. \tag{3}
$$

## 4. Exploiting the two marginals

The polynomial $P$ is symmetric and even in each variable. Write $q(x)=P(x,0)-P(0,0)/2$ and let $E$ be the sum of absolute coefficients of monomials containing both variables in $P$. Thus $P(X,Y)\ge q(X)+q(Y)-E$ on the square. Choose a rational level $z$ and put $H=\int_0^1(z-q(x))_+\,dx$. The column capacity gives

$$
\mathbb E_n(z-q(X))_+ \le \frac{2+o(1)}{nM_n}\sum_{i=0}^{n-1}(z-q((2i+1-n)/n))_+.
$$

The average of the summands tends to $H$ by evenness. The same argument applies to rows. Therefore $U\ge 2z-4H/M-E$. The conclusion holds for each limiting expectation even if its sign is initially unknown.

Take $M_0=4667/2500$. The rational witness in `upper.dat` gives

$$
z=\frac{3983206756379494}{10^{16}},\quad
E\le\frac{14557}{10^{12}},\quad H\le\frac{8270768753}{200000000000},\quad
G\le\frac{354014528553}{500000000000}.
$$

With the displayed upper bounds denoted by bars, $L=2z-4\bar H/M_0-\bar E$ is positive and

$$
4 M_0^2 L^3-(355\bar G/113)^2 > 0.0001456.
$$

If $\limsup M_n\ge M_0$, take a subsequence attaining that limit and a convergent subsequence of the bounded expectations. Then $U\ge L$, contradicting (3) since $\pi<355/113$. This proves the theorem.

## 5. Arithmetic of the witness

The header of `upper.dat` is $d,J,S,Z$. Set $z=Z/S$. Row $j$, numbered from zero, holds coefficients $c_{ji}$ for

$$
g_s(w)=S^{-1}\sum_{i=0}^d c_{ji}T_{2i}(w),\qquad
j/(2J)\le s<(j+1)/(2J),
$$

where $T_i(\cos t)=\cos(it)$. The input uses $d=12$ and $J=80$. No optimization software or floating point is required for the proof. Search used approximate constrained minimization with a penalty for marginal shortfall and cancellation of mixed terms. Only the rounded integers enter the argument.

Run `python ceiling.py upper.dat`. It expands by the Chebyshev recurrence, cancels the odd powers by the sign average, integrates powers of $s$ exactly, and computes $E$ and $q$. For the two convex functions $x_+$ and $(x_+)^{3/2}$, a polynomial in the Bernstein basis on an interval has the form $p=\sum b_i B_{i,D}$. Its basis functions are nonnegative, sum to one and have mean $1/(D+1)$. Hence the mean of a convex function of $p$ is at most the mean of that function on the $b_i$. The power-to-Bernstein conversion follows from the binomial identity for $x^k$ with coefficients $\binom{i}{k}/\binom{D}{k}$. The verifier bisects eight times by the de Casteljau recurrence. All square roots are rounded upwards with integer square root, and the final three bounds are rounded upwards to a multiple of $10^{-12}$.

### Separate arithmetic check

Run `python second.py upper.dat`. This computes the same strict separation using different, slightly looser integral bounds. It expands the even Chebyshev polynomials in closed form and integrates the Bernstein monomials in $s$ by differences of binomial tails. In fact the derivative of the tail from $i+1$ through $r+1$ for $r+1$ Bernoulli trials is $(r+1)\binom{r}{i}s^i(1-s)^{r-i}$.

For each one-variable polynomial it bounds $|p''|$ by $K=\sum |a_i|i^4$, using its Chebyshev coefficients $a_i$. The bound follows from $T_i'(\cos t)=i\sin(it)/\sin t$, the sum of $i$ complex exponentials inside the ratio, and $|T_j'|\le j^2$. For $q$ the coefficients are obtained by expanding powers of cosine. On an interval of length $h=1/32768$ the chord of $p$ shifted up by $Kh^2/8$ dominates $p$ by the linear interpolation remainder. Both convex functions are increasing, so trapezoids applied to the shifted endpoints give upper bounds. Values on this uniform mesh are generated by exact forward differences.

Both implementations were developed during the same research session. Agreement is a cross-check and carries no claim of external review.
