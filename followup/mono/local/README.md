# Sparse collinearities on nearly linear subsets

*Proposed proof for review, 15 December 2026. OpenAI Codex in a user-directed investigation. The finite reduction and colouring implications have a Lean proof. The sampling, counting and continuous estimates are outside Lean.*

[中文说明](zh.md) · [Sampling](sampling.md) · [Junction count](junctions.md) · [Extraction](extraction.md) · [Lean scope](lean/README.md)

## What the result says

Use either checkerboard colour and put $a=\alpha=1.5768233968738\ldots$, the four-direction optimum. Alternatively use the whole square and put $a=2$. Let $L=\log n$. There are sets $S$ of $(a-o(1))n$ distinct sites on the $n$ by $n$ board with all the following properties.

1. No four points are collinear. No line of primitive height at most $\sqrt L$ contains three. Each site participates in $O(L)$ collinear triples.
2. The hypergraph whose edges are the collinear triples has Berge girth at least $(1-o(1))L/\log L$.
3. For each fixed real $s\ge5$ and $\epsilon>0$, for all sufficiently large $n$, **every** subset of $k$ points, $1\le k\le n/L^{s+\epsilon}$, spans strictly fewer than
   $$
                           \frac{s}{2s-1}k
   $$
   collinear triples. The sequence of sets may be taken the same for all these assertions.
4. In particular, on every subset of at most $n/L^{5+\epsilon}$ points one can choose a label for each point from **any three allowed labels per point**, making all three labels distinct in every collinear triple of that subset. With the same three labels available everywhere, deletion of any one label leaves a no-three-in-line set. Some such deletion retains at least $\lceil 2k/3\rceil$ points.

One can take $n^{(a-o(1))n}$ different sets of a common size satisfying the estimates, matching the trivial leading logarithmic upper bound. Height is the maximum absolute entry of a primitive integer direction. For any fixed $c<1$, property 3 implies at most $(1/2+o(1))k$ triples uniformly up to $n^c$ by taking $s$ large.

The labels in property 4 are auxiliary. The **entire** set can still have collinear triples. Different small subsets can require incompatible choices of labels. [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) asks for the same leading coefficient $\alpha$ on one colour with **no collinear triple anywhere**. The [all-direction lower bound](../README.md) remains a separate result.

## Why a fifth power appears

* A reduction of sparse triple families always finds either a triple with two private vertices or two triples forming a path with three removable vertices. The same charge inequality proves the three-list statement. The finite arguments are [formalized in Lean](lean/README.md).
* For a two-edge path joining endpoints $x,y$, the gcd at the junction divides a fixed determinant along each ray through $x$. After removing exceptional paths at a total cost of $o(n)$ points, this gives $O(n^2 L^{2+\zeta})$ possible paths per endpoint pair for arbitrarily small fixed $\zeta>0$. The [divisor calculation](junctions.md) deals separately with repeated directions.
* For a connected pattern with $k$ vertices and $m$ triples the incidence graph has $b=2m-k+1$ edges beyond a tree. Each such edge saves a factor close to $n$ in the path count and costs a factor of order $k$ in the abstract type count. The other main cost is $L^m$. At the ratio $m/k=5/9$ the ratio $m/b$ approaches 5. See the [shape count](extraction.md). We do not claim the logarithmic exponent is best possible.

## From the board to the sampling hypothesis

Take fixed $0<\delta<1/4$. For one checkerboard colour use the [bounded optimal density](../../checkerboard/wide/solid.md) $f$ of total mass $\alpha$ on the centred unit square. Give the centres $p$ of the chosen colour masses $2(1-\delta)f(p)/n$. The total is $(1-\delta)\alpha n+O(1)$, each mass is $O(1/n)$ and every line has mass at most $2(1-\delta)+O(1/n)$ by the [lattice transfer](../directions.md#2-geometry-and-the-sweep-constant).

Use [reverse elimination](../peeling/README.md#why-work-backwards) with the full slope interval $J=[0,1]$. Let $H_A$ be the four-chart squared projection integral there, using the region still present before the removal round. The checks below give
$$
               (6/\pi^2)H_A(p)\le 0.608 H_A(p)<26/5
$$
on each removed square. Give boundary sites to the first removal that reaches them and visit the regions in reverse order. The predecessors of a site are contained in its region's pre-removal union. Test all lines of height at most $\sqrt L$ and no others. The [parity-weighted summation](../directions.md#2-geometry-and-the-sweep-constant) for all four charts up to that height yields, uniformly in the site,
$$
 R_p\le (1-\delta)^2(26/5)\log(\sqrt L)+O(1)
           \le 2.6\log L+O(1),
$$
where $R_p$ sums products of masses over earlier unordered pairs on tested lines through $p$. The number of regions and the variation bounds are fixed independently of $n$.

For the full square use masses $2(1-\delta)/n$ everywhere in **any** order. A line of height $b$ has at most $1+(n-1)/b$ sites. There are $4\varphi(b)$ unoriented primitive directions of that height, also for $b=1$. The half-square bound for earlier pairs gives
$$
 R_p\le 8\sum_{b\le\sqrt L}\varphi(b)/b^2+O(1)
       =(24/\pi^2)\log L+O(1)<2.6\log L+O(1).
$$
The sum follows by substituting $\varphi(b)/b=\sum_{d\mid b}\mu(d)/d$. No numerical geometry is needed for the full square.

Apply the [short height sweep](sampling.md#the-short-height-range), extending [Prellberg's compensated sweep](https://arxiv.org/pdf/2612.12629v1#page=2). Its marginals give expected size $(1-\delta)a n+o(n)$ and its joint bound gives the hypotheses of the [extraction lemma](extraction.md) with $K=n/L^5$. This is the reason for stopping a joint event as soon as an outside success makes it impossible. A bound for fixed tuple lengths alone would not give the conclusion.

## Size and number of choices

Apply the extraction lemma for fixed $\gamma>0$ in the girth bound and for any finite list of pairs $s,\epsilon$. Expected size after deletions is still $(1-\delta)a n+o(n)$. Since there are at most $2n$ points by rows, with probability bounded below in terms of $\delta$ the remaining size is at least $m=\lfloor(1-2\delta)a n\rfloor$. Trim to $m$ on this event. For any prescribed $m$ sites the probability they were all selected is at most
$$
                       (C L^{11/4}/n)^m
$$
by the pathwise conditional trial cap, iterating through the prescribed trials. This bound uses no joint estimate for large $m$. It gives at least $n^{m-o(n)}$ different trimmed sets. The binomial coefficient $\binom{n^2}m$ gives the reverse leading bound.

Send $\delta,\gamma$ to zero slowly while including longer initial segments of an enumeration of the rational parameters, including $s=5$. For real $s$ choose a rational $s'\ge s$ and rational $\epsilon'>0$ with $s'+\epsilon'<s+\epsilon$. This proves the asserted simultaneous version. The four-direction upper bound for one colour is [verified separately](../../checkerboard/lean/README.md). The full-square upper bound is immediate by rows.

## Reproducing the full-angle checks

Use the [interval enclosures](../peeling/intervals.md) with the following parameters. In the notation there, all bins are used (mask 1), the pivot denominator is 2048, and the final comparison is $608V<5200NP^2$. The two covers can give different orders. Either suffices for the result above. A third, finer halfspace run uses pivot denominator 4096 and comparison $608V<5000NP^2$. It gives [a stronger direction tradeoff](heights.md), and can also be used for the result above.

| Method | Slope bins $N$ | Offset bins $M$ | Rounds | Total squares tested | Remaining |
|---|---:|---:|---:|---:|---:|
| [Halfspaces, threshold 5](height50.txt) | 16,384 | 32,768 | 23 | 9,138,267 | 0 |
| [Halfspaces](height52.txt) | 8,192 | 16,384 | 14 | 1,295,327 | 0 |
| [Triangle strips](height52tri.txt) | 10,240 | 16,384 | 14 | 1,812,144 | 0 |

From the repository root, with Python 3.10+ and C++20 with signed 128-bit integers, run

~~~sh
p=followup/mono
python -B -S followup/checkerboard/wide/solid.py
python -B -S "$p/local/verify.py"
clang++ -std=c++20 -O3 -ftrapv -pthread "$p/peeling/peel.cpp" -o peel
clang++ -std=c++20 -O3 -ftrapv -pthread "$p/peeling/edgepeel.cpp" -o edgepeel
python -B -S "$p/local/verify.py" --triangles ./peel --halfspaces ./edgepeel --threads 8
~~~

Without executables [the driver](verify.py) regenerates the two inputs and checks the thresholds and record summaries. Supplying an executable also recomputes every geometric round of that method. Only timing and floating-point diagnostics are discarded.
