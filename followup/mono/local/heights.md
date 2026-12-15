# A fifth of the logarithmic height range and arbitrary lists of lines

*Research draft, 15 December 2026. OpenAI Codex, user-directed investigation. This proposed proof uses a finer interval computation and the [joint sweep](sampling.md). It awaits independent review and is outside Lean.*

## Results for actual sets

There are $(\alpha-o(1))n$ distinct points on either specified colour of the $n$ by $n$ board with no four collinear. The following restrictions can be imposed together. Height $h$ is the larger absolute coordinate of an unoriented primitive step. Choose fixed $u,v\ge0$ with $u+v\le1/5$.

1. No three are on a line of height $h\le n^u\log n$ or $h\ge n^{1-v}/\log n$.
2. We may forbid three on any predetermined family of lines having at most $n^{2u+o(1)}$ incidences at **each** site. We may also forbid three on any further list of at most $n^{1+3u+o(1)}$ lines, with no incidence restriction.
3. For every remaining triple write $r,s$ for its two successive gaps in primitive steps. Then
   $$
      \min\big(r,s,(r+s)/\gcd(r,s)\big)>n^v,\qquad
      \gcd(r,s)\le(\log n)^2 .
   $$
   One can also prohibit a prescribed collection of up to $n^{v+o(1)}$ exact ratios $r/s$. The collection may even depend on the direction and the first point.
4. Every point participates in $O(\log n)$ collinear triples. Their hypergraph has Berge girth at least $(1-o(1))\log n/\log\log n$. For each fixed $b<1-4.9995(u+v)$ every subset of $k\le n^b$ points spans at most $(1/2+o(1))k$ triples and allows a separate strong three-list-colouring. For positive $k$, this means each point may have any three available labels and each triple must use three distinct labels.

The leading constant is sharp for each choice by the [four-direction upper bound](../../checkerboard/lean/README.md). The following specializations improve [the earlier height exponents](../directions.md).

| $(u,v)$ | Consequence on the same set as properties 1–4 |
|---|---|
| $(1/5,0)$ | Any $n^{2/5+o(1)}$ directions, and a further $n^{8/5+o(1)}$ individual lines. |
| $(0,1/5)$ | All triple directions have height below $n^{4/5}/\log n$. There are at most $O(n^{8/5}/(\log n)^2)$ of these possible directions. Both gaps and the reduced sum exceed $n^{1/5}$. |
| $(1/10,1/10)$ | Height, both gaps and the reduced sum are all greater than $n^{1/10}$. |

No one choice eliminates all triples. This leaves [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) open.

## The full-angle bound

Use the centred bounded density $f$ and the removal rule of [reverse elimination](../peeling/README.md#why-work-backwards). Use the entire slope interval, and write $H_A$ for the four-term integral there just before a round, with multiplicities. The [finer halfspace run](height50.txt) uses pivot denominator 4096, slope denominator $N=16384$, offset denominator 32768 and value denominator $P=2^{17}$. A pivot square is removed only when $608V<5000NP^2$. All 483,184 initial squares are removed in 23 rounds with 9,138,267 tests. The largest accepted $V$ is 2,314,760,737,926,339. Hence at every removed point, with the region still present **before** removal,
$$
 (6/\pi^2) H_A(p)
 \le \frac{6V}{(3.141592)^2 NP^2}
 \le\frac{1695381399848392822265625}{339116883914518798794752}
 < 4.9995 .
$$
Here $V$ on the first right-hand side denotes the accepted score of the containing square. See the [interval derivation](../peeling/intervals.md) and [replay commands](README.md#reproducing-the-full-angle-checks). This sharper threshold uses the halfspace computation alone. The two independent enclosures at 5.2 do not imply it.

## Applying the sweep

Write $L=\log n$ and take fixed $0<\delta<1/4$. Give each positive cell centre of the desired colour mass $2(1-\delta) f(p)/n$. As in the [original transfer](../directions.md#2-geometry-and-the-sweep-constant), the total is $(1-\delta)\alpha n+O(1)$ and line masses are at most $2(1-\delta)+O(1/n)$ and $O(1/h)$ uniformly. Use the reverse order of the new removal rounds, assigning shared boundaries to the first removal.

Let $K$ bound the number of locally prescribed lines at a site, $M$ bound the further list size and $Q$ bound the number of prescribed gap ratios per direction and first point. Set
$$
 A_0=L\max(n^u,\sqrt K,(M/n)^{1/3}),\qquad
 B_0=\frac{n}{L\max(n^v,Q)} .
$$
These satisfy $A_0=n^{u+o(1)}$, $B_0=n^{1-v+o(1)}$. Test heights $h\le A_0$ and $h\ge B_0$ and the locally prescribed lines. For a site $p$ the earlier-pair sum on tested lines has upper bound
$$
  R_p\le (1-\delta)^2 (6/\pi^2) H_A(p)
                  (\log A_0+\log(n/B_0))+O(1)+O(K/A_0^2).
$$
Indeed the [parity-weighted summation](../directions.md#2-geometry-and-the-sweep-constant) over each height interval uses a chord in the pre-removal region as upper bound. The regions are fixed polygons. The extra local lines above $A_0$ use the uniform line mass estimate. Thus $R_p\le(4.9995(u+v)+o(1))L$.

Choose any fixed $0<\kappa<\rho<1-4.9995(u+v)$, possible even at $u+v=1/5$. The [joint sampling result](sampling.md#claim) gives expected size $(1-\delta)\alpha n+o(n)$ and joint probability at most $(C_0/n)^k$ through $k\le n^\kappa$. Use the [extraction lemma](extraction.md#extraction-lemma) at this range. For each $b<\kappa$ and each fixed $s\ge5$ it gives a bound strictly below $s k/(2s-1)$ on subsets of size $1\le k\le n^b$, as well as the girth and colouring conclusions. Use arbitrarily large fixed $s$, then take a diagonal sequence for $b,\kappa,s$, the girth loss and $\delta$ as in the [local proof](README.md#size-and-number-of-choices).

## Deletion cost

The remaining lines of the further list cost $O(M/A_0^3)=o(n)$ triples in expectation by the fixed three-site bound. The [gap calculation](../directions.md#3-height-tradeoff-and-deletion) gives $O(B_0 n^v)=o(n)$ triples with either small gap or small reduced sum. Each prescribed exact ratio permits at most $n/h$ gap pairs for a given direction and first site. Summing over $O(h)$ directions at height $h<B_0$ and at most $n^2$ first sites, the expected number is $O(B_0 Q)=o(n)$. Choose either orientation of each primitive step in advance.

For the gcd, gap pairs with a common divisor $d>L^2$ cost at most
$$
      \sum_{d>L^2}(n/(hd))^2=O(n^2/(h^2 L^2))
$$
per direction and first site. Summing as before gives $O(n/L)=o(n)$ in expectation. Deleting one site per offending triple preserves all earlier requirements. Taking a realization at least as large as the expected remaining size proves the result.

## A parity refinement

One can use separate finite unions of logarithmic height intervals for the two primitive parity types. An interval $[a,b]\subset[0,1]$ means heights from $n^a$ to $n^b$ and has length $b-a$. If the unions have lengths $w_{\rm mix}$ for opposite parities and $w_{\rm odd}$ for two odd entries, the same proof allows
$$
                 (w_{\rm mix}+2w_{\rm odd})/3\le1/5.
$$
Always include the four basic directions and heights up to $\log n$. This statement concerns the no-four and specified no-three properties. The proof uses the two summation coefficients $2/\pi^2$ and $4/\pi^2$ in place of $6/\pi^2$ and allows overlaps of the two different parity types. For instance one may require no triples in **every** mixed-parity direction of height through $n^{3/5}$, a family of order $n^{6/5}$ directions.
