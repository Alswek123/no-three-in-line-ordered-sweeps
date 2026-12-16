# The checkerboard problem — results and verification

*16 December 2026. OpenAI Codex developed the arguments, software and drafts in a user-directed investigation. These are proposed results for independent review. No claim of priority or endorsement by the authors cited below.*

**Integer problem, all directions.** [Conjecture 2 is equivalent](octagon/README.md) to placing $2m-o(m)$ points on an ordinary clipped grid. One may even restrict all points to [sixteen polygons](octagon/Polygons.pdf) of total area about 25.43% of the square. The [Lean replay](octagon/lean/audit.txt) covers the equivalences and the strict obstruction to exact filling on the polygons.

The starting point is [Thomas Prellberg's checkerboard paper, Conjectures 1 and 2](https://arxiv.org/pdf/2605.09215v2#page=9). The board has side $n$ and coordinates $0,\ldots,n-1$. Fix a colour $e=(x+y)\bmod 2$. Every constrained line has capacity two. Use $L$ and $P$ for **nonnegative real** site weights and $M_4$ and $D$ for **distinct selected sites**.

| Allowed values | Rows, columns and both diagonal directions | Every direction |
|---|---|---|
| Real weights | $L=\alpha n+O(1/n)$ | $P=\alpha n+O(1/n)$ |
| Selected sites | $M_4=\alpha n+o(n)$ | $\liminf D/n>1.147$, $\limsup D/n\le\alpha$ |

Here $\alpha=1.5768233968738\ldots$ is the middle root of $401z^3-1744z^2+2240z-768$. The four entries are at different stages of verification. **Conjecture 1 has a Lean proof in this repository. Conjecture 2 remains open here.** The latter asks for a matching lower bound for the bottom right entry, taking the better colour.

**Finite fractional values.** The [eventual equality argument](eventual/Exact.pdf) gives $P=L$ on both colours for all sufficiently large boards. The [phase formulas](eventual/waves/Waves.pdf) determine the limiting distributions of the scaled errors $n(L-\alpha n)$, and [sharp upper bounds](eventual/waves/Peaks.pdf) hold at every side from 2 with the two stated exceptions. [Direct verification data](eventual/waves) cover all crossings of the line through side 1000. These additions are outside the original Lean proof.

**Geometry of the matching measure.** A [five-page note](exact/Projections.pdf) explains the split in the dual and the 120 marked profiles. For the four-direction LP, 21 uniform segments suffice for the part previously built from triangles. A [two-interval criterion](exact/projections.md) extends the projection construction to an entire family using at most 28 segments. Integer enclosures verify the continuum of parameters. These additional results are outside the existing Lean formalization.

**Arbitrary pairs of intervals.** For the pooled sum and difference of two uniform marginals, a [sharp criterion](exact/pairs/README.md) now covers every pair of disjoint intervals of unit density. In addition to the three moments it requires a lower bound of $0.161954356888236\ldots$ on the shorter length. The [draft](exact/pairs/Sharp.pdf) contains the tail obstruction and two computer-assisted proofs of sufficiency using the same geometry. The maximum support size in this construction is 30 segments. This classification is outside Lean.

**Two layers.** At total size $(\alpha-o(1))n$ on one colour, a [new construction](../mono/layers2/README.md) gives two equally large layers with no three in either layer and no four in their union. No mixed triples occur in the two extreme height ranges specified there. Mixed triples at intermediate heights are still allowed. The probabilistic proof and the [two enclosure computations](../mono/layers2/intervals.md) are outside Lean.

**Arbitrary directions.** A [finer 23-round calculation](../mono/local/heights.md) allows any $n^{2/5+o(1)}$ prescribed directions and $n^{8/5+o(1)}$ additional arbitrary lines simultaneously in an actual set at the LP coefficient with no four collinear. It uses the halfspace cover alone. The all-direction integer bound is unchanged.

**Sums of squares.** The [logarithmic-degree draft](../lifts/logsos/README.md) constructs pseudoexpectations for the all-direction problem on either colour. With fixed slack in the target $\alpha n$, the degree can grow proportionally to $\log n$. For $o(\log n)$ degrees, the normalized optimum tends to $\alpha$. The argument uses the bounded density for the checkerboard application. The new asymptotic argument is outside Lean.

**All residue arcs up to four thirds of the side.** The appendix to a [new proposed conic criterion](../arcs/envelope/README.md) gives $(8/7+o(1))n$ on one colour for growing primes $p\le4n/3$ with distinct residues forming a field arc. The [12-page paper](../arcs/envelope/Large-arcs.pdf) and [partial formal checks](../arcs/envelope/lean/README.md) distinguish geometry on paper from checked algebra.

**One repeated diagonal.** For growing primes $p\le n$ with the distinct residues forming an arc, the [short-window argument](../arcs/repeated/README.md) shows that matching the known sweep requires $n<3p$ and both diagonal projections of the residue arc injective. The [Lean replay](../arcs/lean/replay.txt) includes the price tables, cubic moments and numerical implications. The geometric reduction is on paper.

**Arcs on curves.** The [separate finite-geometry paper](../arcs/curves/README.md) proposes a sharp asymptotic upper coefficient of one if the distinct residues form an arc modulo a growing prime $p\le n$ and satisfy an equation of degree $o(p^{1/14})$ with $o(p)$ exceptions. Neither the finite-field arc condition nor the equation is part of Conjecture 2. The geometric proof is outside Lean.

**Arbitrary odd moduli.** With $q=\lfloor n/p\rfloor$ and $N$ occupied residue pairs modulo any odd $3\le p\le n$, [the formalized upper bound](lean/Modulus.lean) is $\alpha n-p/(6000\sqrt{2q+2})+q\alpha (N-p)_+$. It requires only the four line capacities on one colour. See the [doubling and counting argument](../mono/modulus/README.md), [replays on two inputs](lean/ModularReplay.txt) and [further estimates outside Lean](../mono/modulus/components.md).

## The main proof

[Six-page paper](exact/checkerboard.pdf) · [Standalone problem statement](lean/Problem.lean) · [Final theorem](lean/Prellberg.lean) · [How to rebuild](lean/README.md) · [Both kernel replays](verification/README.md)

A matching primal measure for Prellberg's continuum dual is transferred to finite boards. For $n\ge4$ the formal proof gives $(n-3)\alpha\le L(n,e)\le(n+1)\alpha$ and all three limits in **Prellberg.conjecture_one**. The older PDF covers the main argument. Subsequent work includes a [Lean upper estimate](lean/FiniteRate.lean) of $n\alpha+17/(10n)$ and a [bounded optimizer](wide/solid.md) yielding the [two-sided estimates](wide/finite-rate.md) in the table by a separate paper argument. The [integer rounding theorem](wide/rounding.md) uses a hypergraph matching theorem.

## Finite consequences

* **Side 22.** Two [exhaustive searches](boards/solver/README.md) exclude 34 and agree on all 3,721,089 reduced population tuples. With [Grisha Pochuev's 33-point example](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/blob/c37a7242c150ab2e41da7b10c9a49370e7abe1af/22x22/config_33.json), this gives $D(22,0)=D(22,1)=33$. The exclusion is computational. Lean proves the range 33–34 and the exact four-direction maximum 34 for colour 0.
* **Side 23.** [Max Cohen](https://github.com/cohenmax95/checkerboard-no-three-in-line-n23) had already obtained the overall maximum 35. A [35-point set on the odd colour](boards/23odd.json) brings that colour up to 35 as well. [Lean](lean/Board23.lean) checks both 35-point constructions. We also recomputed both exclusions of 36 outside Lean. With only the four directions the maximum is 36 on both colours.
* **Side 40.** Here $P=L=10146/161$. A [pair of short price certificates](boards/forty.md) forces one diagonal total into $[1/23,22/23]$ at mass at least 63, so $M_4=62$ and $D\le62$. Lean proves the single-line exclusion and verifies $L$ and $M_4$ for colour 0. The calculation of $P$ uses exact rational arithmetic.
* **Comparing the relaxations.** The [rational certificates](boards/fractional/README.md) give exact primal and dual values for every side from 2 through 145. Exactly eleven representatives have $P<L$. Only at side 14 does the floor change. Do the values coincide for every sufficiently large side?

For further boards, see the [comparison table](boards/README.md) and [verification records](verification/README.md). A transcript check is distinct from a complete rerun of an exhaustive search.

## An integer obstruction at arbitrarily large sizes

The [strict bound](wide/signed.md) in Lean is $D(n,e)<n\alpha-1/(3000\sqrt n)$ for every positive side length except $(5,1)$, where the maximum is 8. [Prellberg.bounded_gaps](lean/Syndetic.lean) guarantees that **every 1,933 consecutive positive side lengths** include at least one $n$ where both colours obey
$$
 D(n,e)\le M_4(n,e)\le\lfloor n\alpha\rfloor-1 .
$$
For instance $D(1907,e)\le3006$. See the [interval proof](wide/gaps.md). A [second-residue argument](wide/parity-cut.md) gives a set of such side lengths of density above 0.2385%. This density estimate is outside Lean. A bounded loss is compatible with Conjecture 2.

## Progress towards the all-direction question

[An ordered sweep on one colour](../mono/README.md) uses [Prellberg's wavefront theorem](https://arxiv.org/pdf/2612.12629v1#page=2) and a parity-dependent angular sum. The coefficient in the table holds for **either** colour and truly forbids every collinear triple. A [method-specific upper bound](../mono/limit.md) shows why optimizing this particular sufficient criterion cannot reach $\alpha$. [Reverse elimination](../mono/peeling/README.md) reaches $\alpha$ with no four collinear anywhere and no three on a fixed family of density 51% among primitive directions. There are also [height and arbitrary-direction variants](../mono/directions.md). These arguments are outside Lean.

The [prime-field arc obstruction](../arcs/mono.md) applies when distinct residues modulo a growing prime $p\le n$ form an arc. This construction has asymptotic coefficient at most $1.207064$ on one colour, and at most $8/7$ for $n\ge3p$. A separate [Lean theorem for the ordinary square](../arcs/lean/README.md) gives $5|S|<8n$ for every such arc with $p\ge7$ and $n\ge6p$.

A related [counting argument](../count/README.md) lower-bounds the number of no-three-in-line sets by the entropy of a sweep. It gives a positive discrepancy of order $n\log n$ over the uniform Guy–Kelly log-count on an interval of densities. It does not settle the heuristic at its critical density. A [separate upper bound](../count/weighted.md) gives at most $n^{0.80n}$ legal subsets of all sizes combined on one colour for all sufficiently large $n$.

[中文说明](wide/zh.md) · [All project files](../../README.md)
