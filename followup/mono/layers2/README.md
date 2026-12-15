# Two simultaneous no-three-in-line layers on one checkerboard colour

*Research draft by OpenAI Codex in a user-directed investigation, 15 December 2026. Proposed proof for review. The new construction, sweep and numerical inequalities here are outside Lean.*

[中文说明](zh.md) · [Geometric verification](intervals.md) · [Joint inclusion lemma](../local/sampling.md)

## Result

On either colour of an $n$ by $n$ checkerboard there are **disjoint** sets $A,B$ with
$$
             |A|=|B|=(\alpha/2-o(1))n,\qquad
             \alpha=1.5768233968738\ldots .
$$
Both $A$ and $B$ have no three collinear, in **every** direction. Their union $S$ has at most three points on any line. In addition, with $\eta=1/400$, each line of height at most $n^\eta\log n$ or greater than $n^{1-\eta}/\log n$ meets **the union** in at most two points.

Here height is the larger absolute coordinate of a primitive direction vector. For any surviving collinear triple, if $r,s$ are its successive positive gaps in primitive lattice steps, we may also impose
$$
         \min\left\{r,s,\frac{r+s}{\gcd(r,s)}\right\}> n^\eta .
$$
Thus every conflict is mixed between the two layers and belongs to the intermediate range of heights. The graph of triples, regarded as a 3-uniform hypergraph, can simultaneously have maximum degree $O(\log n)$ and Berge girth at least $(1-o(1))\log n/\log\log n$.

The four-direction upper bound gives the same leading coefficient $\alpha$ on $S$, since all four directions are tested on the union. We do not know how to eliminate the remaining mixed triples without an appreciable loss. This leaves [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) open. In particular $\alpha/2$ is smaller than the [known construction on a single layer](../README.md). The point is to **combine** the layers subject to simultaneous caps and attain the optimal mass under these rules.

## Splitting the density

Take the [bounded optimal density](../../checkerboard/wide/solid.md) $f$ on the centred unit square. It is the sum of 1,400 marked affine triangle densities, preserving repetitions. Set each summand to zero on the boundary of its triangle. We split $f$ as
$$
                   f(p)=g(p)+g(-p)
$$
with $g$ invariant under interchanging the two coordinates. This allows a different visiting order for each layer.

For a triangle let $(u,v)$ be its centroid and $x=\max(|u|,|v|),\,y=\min(|u|,|v|)$. Choose an integer $c$ as follows.

* If some coordinate is strictly between $-1/10$ and $1/10$ at **all three** vertices, use $c=142$.
* Otherwise use the first applicable column of the table.

| Condition | $x<0.38$ | $y>0.245$ | remaining |
|---|---:|---:|---:|
| $uv\le0$ | 114 | 79 | 38 |
| $uv>0$ | 156 | 114 | 145 |

Multiply the summand by
$$
                  1/2+\operatorname{sgn}(u+v)c/1000
$$
and sum to get $g$. The signs never vanish, as checked on the triangles. The rules are unchanged by interchange, and opposite triangles have complementary factors. This proves the splitting and gives both parts mass $\alpha/2$.

## The geometric inequality

For a closed union $U$ of squares, invariant under coordinate interchange, set
$$
 F_U(t,z)=\int_{\mathbb R}g(z-ty,y)\mathbf1_U(z-ty,y)\,dy,
 \quad
 C(a,b)=\frac{199}{200}a^2+\frac1{200}(a+b)^2 .
$$
Use two charts, with the slope parameter now signed. For $p=(X,Y)$ put
$$
 H_U(p)=\int_{-1}^{1}
     \sum_{z\in(X+tY,\,Y+tX)}
             C\big(F_U(t,z),F_U(t,-z)\big)\,dt,
$$
counting both terms even when equal.

Start with squares covering the support. In one round remove any squares, together with their interchanges, for which
$$
                     0.608 H_U(p)<1                         \tag{1}
$$
holds everywhere, using the union **before** removing any squares of the round. The [full finite cover](intervals.md) ends with no squares left. Each layer uses the reverse order of the rounds. In layer $A$ assign the site $p$ to the first round in which a removed square contains $p$. In layer $B$ use the round assigned to $-p$. Interleave both layers by round, in reverse order with arbitrary ties.

For a site of layer $A$ assigned to the round with union $U$, all its predecessors belong to $U$ for layer $A$ and $-U$ for layer $B$. Their corresponding projection bounds use $F_U(t,z)$ and $F_U(t,-z)$. This follows by the change of both coordinate signs, leaving the slope parameter unchanged. For a site of layer $B$ the same description applies at the reflected position. In particular the other layer in the second term of $C$ cannot be bounded by simply using the same offset with the same density.

## One site, one trial

Fix $0<\delta<1/4$. At each cell centre $p$ of the desired colour use the single mass
$$
                      m_p=2(1-\delta)f(p)/n .
$$
Visit only positive masses. **Before** the sweep assign each such site a single label $A$ or $B$, independently with probabilities $g(p)/f(p)$ and $g(-p)/f(p)$. We now fix a good assignment. This preliminary randomization avoids treating one grid site as two candidates.

For each of the finitely many pre-removal regions and each label, the mass of that label in the corresponding region on any line of height $b$ differs from its mean by at most
$$
                   O\!\left(\sqrt{\log n/(nb)}\right).       \tag{2}
$$
Indeed there are $O(n/b)$ sites with masses $O(1/n)$. Hoeffding's inequality and a union bound over $O(n^4)$ lines and a fixed number of regions give the claim with probability tending to one. The same argument on the whole grid gives total mass $(1-\delta)\alpha n/2+o(n)$ for either label, using ordinary Riemann sums. Fix labels satisfying all these statements.

Each line has physical mass at most $2(1-\delta)+O(1/n)$ by the [lattice transfer](../directions.md#2-geometry-and-the-sweep-constant), independent of labels. On lines in the two specified height ranges use one tested piece, the full line. On every intermediate line use two tested pieces, one per label. These tests ensure the layer and union caps at the specified heights.

## The earlier pairs

For a site $p$ let $R_p$ sum products $m_i m_j$ over earlier unordered pairs on its tested pieces. Bound the pair sum on each piece by half the square of its earlier mass. First ignore the errors in (2). The mass bound on each line for one layer is the corresponding projection times $2(1-\delta)/(d b)$, up to $O(1/n)$, where $d=1$ for two odd primitive entries and $d=2$ otherwise. For a whole line the bound uses both projections. Indeed these are the sums of the **expected** masses over the two pre-removal masks. They have bounded variation on chords and in the angular parameter, by restricting the finitely many affine summands to polygons as in [the original transfer](../peeling/README.md#from-the-continuous-order-to-actual-sites). Boundary assignments only decrease these upper bounds.

The errors cost $o(\log n)$ uniformly. For $b\le n/(\log n)^2$, use $O(b)$ directions at height $b$ and the $O(1/b)$ bound on each expected line mass. Squaring with (2) adds at most a constant times
$$
 \sum_{b\le n/(\log n)^2} b
 \left(\frac1b\sqrt{\frac{\log n}{nb}}+\frac{\log n}{nb}\right)
       =o(1).
$$
The $O(1/n)$ Riemann errors add $O(1)$ in total. For taller lines use the deterministic $O(1/b)$ bound for either mass. The full cost there is $O(\log\log n)$.

The two intervals of heights tested on the union have total logarithmic length $2\eta\log n+O(\log\log n)$, with $2\eta=1/200$. For the rest of the height range use only the square of the projection of the site's own label. The [parity-weighted primitive sums](../README.md#2-the-parity-factor) give the coefficient $6/\pi^2$ in each signed chart after the half-square bound. This proves, using (1), that for $p$ in layer $A$
$$
 \frac{R_p}{\log n}\le (1-\delta)^2\frac6{\pi^2}H_U(p)+o(1)
 \le \frac6{0.608\,\pi^2}+o(1)<0.99989
$$
for all sufficiently large $n$. For layer $B$ use $H_U(-p)$. The last strict inequality follows already from $\pi>3.141592$.

## Extraction

Apply the [joint inclusion sweep](../local/sampling.md) with $\rho=0.00011$ and $\kappa=0.000105$. There is a fixed positive slack in the preceding bound. Each label is selected with expected total size $(1-\delta)\alpha n/2+o(n)$. The joint bound for pairs is at most $(1+o(1))m_i m_j$ uniformly, so the variance of each size is $o(n^2)$. Both sizes concentrate simultaneously up to $o(n)$ in probability.

For the forbidden gaps count at most $O(n^{1+\eta}/b)$ ordered gap pairs per direction at height $b$. For a small first or last gap this is direct. For reduced sum at most $n^\eta$, sum over such reduced sums $d$, allowing at most $d$ coprime splits and $n/(bd)$ multiples per split. There are at most $n^2$ starts, $O(b)$ directions at height $b$, and the inclusion probability of any specified triple is $O(n^{-3})$. Summing through $n^{1-\eta}/\log n$ gives $O(n/\log n)$ expected violations.

Delete one point per forbidden triple and apply the [extraction lemma](../local/extraction.md) with $K=n^\kappa$. Its hypotheses hold by the tested heights and the growing-tuple inclusion bound. The expected cost of all deletions is $o(n)$. In addition to the stated degree, girth and four-point requirements, this gives fewer than $(1/2+o(1))k$ triples on every nonempty $k$-subset up to $n^{1/10000}$ by taking the parameter $s$ of that lemma large. Use Markov's inequality together with the two size estimates, trim the larger label and take a diagonal choice sending $\delta$ and the tolerances to zero. This proves the claim.
