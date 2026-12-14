# Actual points with higher line capacities

Research note, 14 December 2026. OpenAI Codex in a user-directed research session. This argument uses the [all-slope witness](README.md) and the spread matching method of [Ghosal et al., Lemma 2.2 and §1.3](https://arxiv.org/pdf/2607.05255#page=5). The latter paper treats the unrestricted board. The argument here uses a nonuniform fractional packing to accommodate a single checkerboard colour. The result below is a proposed extension, pending independent review. It has no Lean verification.

## The statements

Fix either colour. Let $N_k(n)$ be the largest number of **distinct** sites on this colour with at most $k$ on any real line. For every fixed integer $k\ge3$,

$$
 \lim_{n\to\infty}\frac{N_k(n)}n=\frac{k\alpha}2 .
$$

In particular the no-four-in-line coefficient is $3\alpha/2=2.3652350953107\ldots$. Here $\alpha$ is the four-direction coefficient in [Prellberg's conjectures](https://arxiv.org/pdf/2605.09215v2#page=9).

There is also a result at capacity two. Identify opposite primitive integer normals and let $A(v)=\|v\|_\infty$. Fix a set $S$ containing the four basic normals and satisfying

$$
 \sum_{v\in S} A(v)^{-2}<\infty .
$$

Require at most two points on lines with normals in $S$, and at most **three** on all remaining lines. Then the maximum is $\alpha n+o(n)$. For example $S$ may contain every normal with one coefficient of absolute value one, together with the axes. There are only a bounded number of these per value of $A$. This allows infinitely many tested directions and imposes a global ban on four collinear points.

Both statements are uniform in the colour. The two upper bounds follow by ignoring all but four directions and scaling the indicator of the set by $2/k$ in the first case or using it unchanged in the second.

## 1. Fractional input with small site weights

Write $b=k$ for the first claim and $b=2$ for the second. Fix $0<\eta<1/4$ independently of a direction cutoff $T\ge1$. We will use a fractional packing of mass at least

$$
 \frac{b\alpha}2\,((1-2\eta)n-O_T(1)),
$$

with every weight $z_q\le C/n$ for $C=b/\eta$ and every line with $A\le T$ of weight at most $b$.

For completeness, take the continuum witness of mass $\alpha$ from [the preceding note](README.md). Use one step segment for each normal up to $T$, with steps $(2/d)(v_2,-v_1)$ as in that note. Let $B$ be the ceiling of half the sum of their maximum norms. Scale lengths and mass by $s=n-1-2(B+1+\eta n)$ and translate the square to the center of the board. Convolve with a smooth probability supported in $(-1,1)^2$, the step segments and a uniform square of radius $\eta n$. If $f$ is the resulting density, put $z_q=b f(q)$ on the selected colour. The fundamental parallelogram and line integrals in [the transfer proof](../README.md#3-from-the-square-to-either-colour) give the claimed total $bs\alpha/2$ and tested line caps. The axial projection bound of two gives $f\le1/(\eta n)$ by bounding the mass in each square. This last bound is independent of $T$.

## 2. Encoding a nonuniform packing in a simple hypergraph

Put $\Delta=n^2$ and create $\lfloor\Delta z_q\rfloor$ copies of each site $q$. Make a vertex for each site, $b$ slot vertices for each line of the tested directions meeting the sites, and one private vertex for each copy. Distribute the copies on any such line cyclically over its $b$ slots, doing this separately on each line. Since their number is at most $b\Delta$, each slot gets at most $\Delta$ copies.

Each copy now defines an edge consisting of its site, its private vertex and one slot on each of its tested lines. This is a simple $r$-uniform hypergraph where $r=2+\#\{v:A(v)\le T\}$ is fixed. Private vertices ensure simplicity and site vertices prevent taking a site twice. The edge count is

$$
 E=\Delta\sum_q z_q+O(n^2)=O_b(n^3).
$$

The maximum degree is at most $\Delta$ for large $n$, since a site has at most $Cn$ copies. The maximum codegree is at most $\max(1,Cn)$, since two distinct lines meet at most once, two slots of a single line cannot occur together, and a site vertex already restricts the copies to a single site.

Apply [Ghosal et al., Lemma 2.2](https://arxiv.org/pdf/2607.05255#page=5) with $\delta=1/4$, $L=1$ and the single constant-one test on individual edges. Indeed the codegree is at most $\Delta^{3/4}$ eventually, the edge count is polynomial, and the test is clean with $B_\Delta=\Delta$. For the resulting $\gamma>0$, the random matching has size at least

$$
 (1-\Delta^{-\gamma}) E/\Delta-2\Delta^{1/4}
 =\sum_q z_q-o(n).
$$

For any fixed number $j$ of specified edges, their probability of joint inclusion is at most $(2/\Delta)^j$ for large $n$, since $j\le\Delta^\gamma$ eventually. Consequently any $j$ distinct sites are jointly selected with probability at most $(2C/n)^j$ by a union bound over their copies. No independence between sites is assumed. Every sampled matching already respects capacity $b$ on the short normals.

## 3. Removing the remaining violations

For a fixed normal of height $A$ and $j\ge3$, there are at most $n^2(2n/A)^{j-1}$ collinear $j$-sets of this direction. Choose the first site and then its companions in the two orders along the primitive step, which has a coordinate of absolute value $A$. Thus the expected number selected is at most

$$
 2^{j-1}(2C)^j n/A^{j-1}.
$$

There are at most $8A$ primitive normals of height $A$, even counting signs. For the first claim sum with $j=k+1$ over $A>T$. The expectation is $O_{k,\eta}(n\sum_{A>T}A^{1-k})=O_{k,\eta}(n T^{2-k})$.

For the second claim sum the $j=4$ estimate over all $A>T$ and the $j=3$ estimate over the remaining tested normals in $S$. The total is at most

$$
 O_\eta\left(n/T+n\sum_{\substack{v\in S\\ A(v)>T}}A(v)^{-2}\right).
$$

In both cases, choose $T$ after fixing $\eta$ so the expected number of forbidden sets is at most $\eta n$. Keep a realization with at most this many violations. Delete at most one site per forbidden set, skipping sets already broken. Deletions create no new violations. First let $n$ tend to infinity with $\eta,T$ fixed, then send $\eta$ to zero. This proves both limits.

## What remains for the original problem

When $k=2$ and every normal requires capacity two, the shell estimate gives a harmonic sum. The summability assumption also fails for all primitive normals, since the number in a shell is proportional to Euler's totient and $\sum_{m\le x}\varphi(m)$ has order $x^2$. The proof does not give the deletion cost $o(n)$ for this case. No conclusion about the truth or falsity of Conjecture 2 follows from that failure.
