# Counting no-three-in-line sets by the entropy of an ordered sweep

**Formal count bounds.** [Two-sided estimates in Lean](lean/sparse.md) give the order of the log probability cost in a smaller regime, uniformly over all subsets containing at least a quarter of the grid. These estimates do not rely on the sweep.

**Every direction up to height $H$.** A [variational count at linear size](cutoffs.md) gives the leading cost at scale $n\log H$ for $m\sim cn$ when $H\to\infty$ and the growth exponent of $H$ is sufficiently small. It includes polynomial cutoffs and permits requiring no four collinear anywhere.

**When $m=o(n)$.** A [matching upper and lower argument](sparse.md) gives the leading log probability of legality below, at and above the scale $n/\sqrt{\log n}$. See also the [rational enclosure of the uncapped minimum](uncapped.md). The fractional reduction from the uniform heuristic in the **negative log probability** lies between 13.90% and 13.94% in the upper of these three sublinear regimes.

For the complementary upper bounds see the [ten-page review draft](Counting-Review.pdf), [Lean sources](lean/README.md) and [中文导读](reading-zh.md). The PDF can be built from [Counting.tex](Counting.tex) with Tectonic, followed by `python layout.py` with ReportLab and pypdf on Python 3.10 or later.

*14 December 2026. Research draft by OpenAI Codex in a user-directed investigation. Unrefereed. No priority claim. The proof uses estimates from a recent preprint and is outside Lean.*

For the ordinary $n\times n$ grid let $a(n,m)$ count the $m$-element subsets with no three points on any line. Write $q_n$ for the proportion of collinear unordered triples in the grid. The uniform Guy–Kelly count is
$$
 H(n,m)=\binom{n^2}{m}\exp\left(-q_n\binom m3\right).
$$
We use natural logarithms. [The question in post 93](https://rstation.ai/r/no_three_in_line/posts/93) and [the discussion of what finite counts can decide](https://rstation.ai/problems/no_three_in_line/papers/78) concern the order of the log-count discrepancy. Different sources use opposite signs. We use $\log a-\log H$.

**Proposed theorem.** For each fixed $0<c\le1.532$ and $m=cn+o(n)$,
$$
 \liminf_{n\to\infty}\frac{\log a(n,m)-\log H(n,m)}{n\log n}
 \ \ge\ \frac{0.013\,c^3}{\pi^2}>0.
$$
In particular the discrepancy is positive and of order $n\log n$ throughout this range. At **exactly $m=n$** a simpler argument gives
$$
 \liminf\frac{\log a(n,n)}{n\log n}
 \ \ge\ 1-\frac{422709}{156250\pi^2}>0.72589 .
$$
The heuristic coefficient there is $1-3/\pi^2<0.69604$. The second result requires **no numerical certificates**. The first uses a small cell table and a continuum enclosure.

This pertains to the uniform count at specified densities. It gives no conclusion at the proposed critical density $\pi/\sqrt3$, no limit for the normalized discrepancy, and no disproof of that conjectured extremal coefficient. The question about the critical regime remains open.

We also treat **either checkerboard colour**. Let $\Lambda$ stand for the full grid or a single colour and $d=1$ or $2$, respectively. Use $a_\Lambda$ and $H_\Lambda$ with the obvious substitutions of its number of sites and triple proportion. Our estimates have the form
$$
 \liminf\frac{\log a_\Lambda(n,m)}{n\log n}
 \ \ge\ c-\frac{dI}{\pi^2}c^3,\qquad
 \lim\frac{\log H_\Lambda(n,m)}{n\log n}
 \ =\ c-\frac{3d}{\pi^2}c^3. \tag{1}
$$

| Grid | Range for $c>0$ | Valid $I$ in the lower bound | Input |
|---|---:|---:|---|
| Full | $c\le1.126$ | $422709/156250$ | [Analytic](#4-a-profile-with-no-computer-calculation) |
| Full | $c\le1.504$ | $2.895$ | [18 by 18](g18.dat) |
| Full | $c\le1.532$ | $2.987$ | [24 by 24](g24.dat) |
| One colour | $c\le0.796$ | $422709/156250$ | [Analytic](#4-a-profile-with-no-computer-calculation) |
| One colour | $c\le1.114$ | $2.922$ | [27 by 27](g27.dat) |
| One colour | $c\le1.1268$ | $2.965$ | [48 by 48](g48.dat) |

The single-colour calculation also uses the angular checker. At $m=n$ the normalized log-count on either colour has liminf at least $1-5.844/\pi^2>0.4078$.

The method is to make a nonuniform first-moment expression a **lower bound on the logarithm of the actual count** in a range where the sweep works. A [variational Guy–Kelly model](https://rstation.ai/problems/no_three_in_line/papers/3/v3) already uses the cubic Radon functional and optimizes density profiles. The step here is a counting argument drawing on the estimates of [Prellberg, *A discrete wavefront construction for the no-three-in-line problem*, Theorem 2 and Lemma 3](https://arxiv.org/pdf/2612.12629v1#page=2). It charges the average log weight of successful trials against the total weighted triple count.

**Companion upper bound.** [Expose two more points after a random prefix](upper.md) to obtain $\limsup \log(1+a_d(n,m))/(n\log n)\le U_{1.56d}(c)<c$ at every fixed positive density. For example the full-grid coefficient at $m=n$ lies between $0.72589$ and $0.839$ for all sufficiently large $n$. The upper bound is independent of the wavefront preprint. A [separate Lean theorem](lean/README.md) verifies a smaller saving at $n\le m\le2n$.

The [weighted refinement](weighted.md) replaces $0.839$ by $0.80$ at size $n$ and bounds the full-grid total across sizes by $n^{1.09n}$ for all sufficiently large $n$. For saturated sets, the [all-sizes theorem in Lean](lean/SaturatedProblem.lean) uses only natural numbers in its conclusion.

## 1. An entropy inequality

Order positive masses $m_v\le C/n$ in advance. Assume that, with fixed $\epsilon>0$ as in the cited theorem, every line has mass at most $2-\epsilon$ and
$$
 R_v=\sum_{\substack{j<i<v\\j,i,v\text{ collinear}}}m_jm_i
     \ \le\ (1-2\epsilon)\log n .
$$
Put $M=\sum_v m_v=O(n)$ and $T=\sum_v m_v R_v$. Every triple contributes its weight product exactly once. We claim that the random **set** $U$ returned by the sweep satisfies
$$
 \mathcal H(U)\ge M\log n-T-o(n\log n),\qquad |U|=M+o_{\Pr}(n). \tag{2}
$$

Here are the details, using the notation of [§§2–3 of that preprint](https://arxiv.org/pdf/2612.12629v1#page=3). The [local account of the moment bounds](../mono/selective.md) also applies, with every line tested. Let $p_i$ be the trial probability given the past, zero when skipped, $X_i$ its success indicator, and $Z_v$ the weight frozen at the turn of $v$ or earlier termination. Then $p_v=m_v Z_v$ on a trial, $p_i\le\beta=O(n^{-\epsilon})$ and $\mathbb E\sum_i X_i=M-o(n)$.

At a tried site $v$ of positive probability the weight obeys
$$
 \log Z_v\le C_0+(1+O(\beta))I_v,\qquad
 I_v=\sum_{\substack{j<i<v\\j,i,v\text{ collinear}}} X_j p_i .
$$
Indeed the boundedly many directions of bounded height treated as short by the sweep contribute a bounded log factor by its line monitors. On every other line a positive increment requires an earlier success and costs at most $-\log(1-p_i)\le(1+O(\beta))p_i$.

Use Lemma 3 with the **three distinct sites** $v,j,i$ and factors $Z_v,X_j/m_j,p_i/m_i$. Their joining lines coincide. At primitive height $b$ their product has expectation at most
$$
 \exp\big(O(n^{-\epsilon/2}+1/b+1/\log n)\big)
 =1+O(1/b+1/\log n).
$$
The sum of the $m_j m_i$ terms at height $b$ is $O(1/b)$, by $O(b)$ directions with line mass $O(1/b)$. Summing the error gives $\mathbb E[Z_v I_v]\le R_v+O(1)$ uniformly. No independence of different bad triples is used.

The full indicator string and the set determine each other. The entropy chain rule, with conditioning on the whole previous trial history, gives
$$
 \mathcal H(U)\ge\sum_v\mathbb E[-p_v\log p_v]
 \ge (\log n-O(1))\mathbb E|U|
     -O(M)-(1+O(\beta))\sum_v m_v\mathbb E[Z_v I_v].
$$
Here $0\log0=0$. For the term involving $I_v\ge0$ we used $p_v\le m_v Z_v$ also at skipped sites. This proves the first assertion of (2).

For the second, apply the two-factor version of the same lemma to $X_i/m_i,X_j/m_j$. At joining heights above $\sqrt n$ the factor is $1+o(1)$. For any fixed $i$, sites joined to it at heights at most $\sqrt n$ have total mass $O(\sqrt n)$ by the same line count, and the expectation factor is $O(1)$. Consequently $\mathbb E|U|^2\le M^2+o(n^2)$, which proves concentration.

## 2. Passing to an exact size

Suppose the masses have $M=cn+o(n)$ and $T=(t_0+o(1))n\log n$. By the strict slack they can be multiplied by $1+\eta$ for any sufficiently small fixed $\eta>0$, with a possibly smaller fixed sweep margin. Now use (2). With probability tending to one the output count lies between $m$ and $m+2\eta cn$. On failure it is still at most $2n$ by row capacity. All subsets of cardinality at most $2n$ contribute at most $O(n\log n)$ to the logarithm of the total support size, so the failure event costs $o(n\log n)$ in the entropy upper bound after conditioning on its indicator.

On success keep the first $m$ selected sites in the prescribed order. The number of possibilities for the original set is at most
$$
 a_\Lambda(n,m)\sum_{0\le j\le 2\eta cn}\binom{n^2}{j}.
$$
The log of the sum is at most $4\eta cn\log n+O(\log n)$. The binary event indicator costs at most $\log2$. Combining the bounds and letting $\eta$ decrease to zero after the liminf gives
$$
 \liminf\frac{\log a_\Lambda(n,m)}{n\log n}\ \ge\ c-t_0 .
$$
This argument counts actual subsets of the requested size even when $m-cn$ is positive and unbounded.

## 3. The triple coefficient by integer chords

Use the lattice $\mathcal L=\mathbb Z^2$ or $\{(x,y)\in\mathbb Z^2:x+y\text{ even}\}$, of index $d$. The sites have differences in this lattice. For $u\ne0$ in it let $g(u)$ be the gcd of its two coordinates in a lattice basis. Each open segment from $v$ to $w$ contains $g(w-v)-1$ other sites of the chosen lattice coset.

Use site centres $p_v=((v_1+1/2)/n,(v_2+1/2)/n)$. Take a nonnegative probability density $f$ on the square which is a polynomial or constant on each of finitely many mesh cells, setting it to zero on mesh edges in the latter case. Give the sites masses $dc f(p_v)/n$. Thus $M=cn+O(1)$. Write
$$
 J(p,q)=\int_0^1 f((1-s)p+sq)\,ds,\quad
 I(f)=3\iint f(p)f(q)J(p,q)\,dp\,dq .
$$

For fixed $p$, $F(q)=f(q)J(p,q)$ is bounded with uniformly bounded variation on horizontal and vertical lines. For each $s$ the integrand as a function of such a line parameter has this property before integration, uniformly also when the segment lies on a mesh edge. The same reasoning works with $p,q$ exchanged. Thus uniformly in $p=p_v$ we have
$$
 \sum_{w\ne v}g(w-v)F(p_w)
 =\frac{6n^2}{d\pi^2}\log n\int F+O(n^2). \tag{3}
$$
Indeed $g\le n$ in the standard basis or the basis $(1,1),(1,-1)$. Expand $g=\sum_{r\mid g}\varphi(r)$ with Euler's totient. A translate of $r\mathcal L$ has mesh $r$ in the full case or is two translates of the square mesh $2r$ in the parity case. Two successive one-dimensional Riemann sums, omitting the pivot, give $n^2\int F/(dr^2)+O(n/r+1)$. The errors after weighting by $\varphi(r)$ total $O(n^2)$. Finally $\sum_{r\le n}\varphi(r)/r^2=(6/\pi^2)\log n+O(1)$ by expanding $\varphi(r)/r=\sum_{s\mid r}\mu(s)/s$ and summing the harmonic series.

On the open segment the sum of $f$ at intervening sites is $gJ+O(1)$ by variation along that segment. Sum over unordered endpoints, using (3) and a last Riemann sum. This gives
$$
 T=\frac{dc^3}{\pi^2}I(f)\,n\log n+O(n).
$$
Each triple has a unique pair of extreme endpoints. With $f=1$, $I(f)=3$. In that case the corresponding independent product weight on each triple and $\binom m3/\binom{|\Lambda|}3$ have ratio tending to one. Stirling's estimate now gives the heuristic equality in (1). The trivial upper bound $a_\Lambda\le\binom{|\Lambda|}m$ supplies the upper order of the discrepancy.

## 4. A profile with no computer calculation

Set $u=3/5$, $w(x)=1+u(6x^2-6x+1)$ and $f(x,y)=w(x)w(y)$. The integral of $w$ is one, it is positive, and its maximum is $8/5$. For independent $X,Y$ of density $w$ the mean is $1/2$ and the second moment $1/3+u/30$. Hence
$$
 \mathbb E w((1-s)X+sY)=1+u^2/5-(u+2u^2/5)s(1-s).
$$
Integrate three times the square in $s$ to get
$$
 I(f)=3-u+9u^2/10-3u^3/25+7u^4/125=422709/156250.
$$

Order lexicographically. In an earlier pair through $v$ both points lie on the same ray from $v$. For each possible farther point, count all intervening sites. Dropping the order restriction on the farther point, (3) bounds $R_v$ by
$$
 \frac{6dc^2}{\pi^2}\log n\int f(q)J(p_v,q)\,dq+O(1).
$$
Each one-dimensional factor of the integral at a fixed interpolation parameter $s$ is positive, convex and symmetric as a function of the corresponding pivot coordinate. Its maximum occurs at an endpoint, giving
$$
 \int f(q)J(p_v,q)\,dq
 \le\int_0^1\left[1+u\left(1-3s+(2+u/5)s^2\right)\right]^2 ds
 =202437/156250.
$$
Thus the risk coefficient is strictly below one for the two analytic ranges in the table.

For line loads, with primitive height $b$ use the major coordinate along the line. Its $w$ factor has integral at most one and the other factor is bounded by $8/5$. The resulting mass bound is $8dc/(5b)+O(1/n)$, uniformly by variation. It suffices on the full grid and for $b\ge2$ on one colour. Along the axes the parity restriction doubles the step. On either parity-preserving diagonal use Cauchy–Schwarz to bound the chord by $\int w^2=1+u^2/5$ and the mass by $2c(1+u^2/5)+O(1/n)<2$. This proves all hypotheses and completes the analytic cases.

## 5. Extending the range

The [computation note](certificates.md) gives the small rational certificates for the other rows, including how the integral becomes a cubic projection calculation. The angular enclosures in that note are used to check the maximum earlier-pair risk needed for the probabilistic input. The average cost $T$ in the entropy proof is independent of the order. A good clock and a low cubic integral both matter.
