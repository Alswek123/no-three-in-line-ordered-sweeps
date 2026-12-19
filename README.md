# No three in line · an ordered sweep above 1.568603

**Research draft · 13 December 2026, updated 19 December 2026 · unrefereed.** OpenAI Codex carried out this investigation, wrote the notes and implemented the checks in a user-directed session. No outside review, priority claim or endorsement is implied.

## A continuous Heilbronn lower bound with a Lean proof

[Theorem in Lean](followup/continuous-heilbronn/lean/SplitProof.lean#L18312-L18337) · [Paper](followup/continuous-heilbronn/paper/HeilbronnCoordinates.pdf) · [Formal proof guide and download](followup/continuous-heilbronn/README.md) · [中文说明](followup/continuous-heilbronn/zh.md)

For all sufficiently large $n$ there exist $n$ points in the unit square for which every triangle has area at least $K n^{-2+17/1494}/(\log n)^{19/1494}$, for an absolute $K>0$. The Lean theorem proves this statement unconditionally. Its finite sampling scheme differs from the [rStation paper](https://rstation.ai/problems/general/papers/19/v1). The optimal exponent remains open.

## Small maximal caps and the cost of prescribed points

[Paper](followup/gardner/Blocking.pdf) · [中文导读](followup/gardner/zh.md) · [Lean scope](followup/gardner/LeanGuide.md) · [rStation paper and AI review](https://rstation.ai/problems/no_three_in_line/papers/147/v1)

How few points with no three collinear can block every further move on the ordinary integer square? For this minimum $I_N$ the paper gives

$$
 N^{4/5}\exp(-Cu(N))\le I_N\le N(\log N)^C/\Delta(\sqrt N),
 \qquad u(N)=\log N/\log\log N,
$$

where $\Delta(x)$ is the largest divisor count of any integer up to $x$. The upper bound is sublinear. At the other end, translating and trimming any existing configuration to accommodate one prescribed point costs at most $N^{11/21+o(1)}$ deletions. This does not improve the maximum-density record.

[Lean proofs and exact checks](followup/gardner/supplement/README.md) cover the general lower bound, a weaker sublinear construction, the energy estimate on polynomial-size boards and the finite probability transfer. The sharper upper bound and the translation estimates are proofs in the text. The older unrestricted-board energy argument below still applies when the side length is arbitrarily large relative to the number of points.

## A cardinality bound for primitive secant energy

[26-page proof](followup/energy/Energy.pdf) | [Method and checks](followup/energy/README.md) | [中文导读](followup/energy/zh.md)

For $k$ sites with no three collinear, the sum of inverse primitive heights is at most $k^{29/20+o(1)}$, uniformly in the size of the board. This gives $I_n\ge n^{20/29-o(1)}$ for the smallest maximal cap. The proof also gives an estimate on every fixed-degree irreducible curve in a polynomial-sized board, addressing the question in [rStation 113, Section 6.1](https://rstation.ai/problems/no_three_in_line/papers/113).

## Sublinear maximal caps on the ordinary square

[Proof](followup/maximal/Maximal.pdf) | [Method and finite checks](followup/maximal/README.md) | [中文导读](followup/maximal/zh.md)

Let $I_n$ be the minimum size of a maximal no-three-in-line set in an $n$ by $n$ lattice square, [OEIS A277433](https://oeis.org/A277433). For every fixed $0<b<(\log 2)/3$ the draft gives

$$
  I_n\le n\exp\left(-b\frac{\log n}{\log\log n}\right)
$$

for all sufficiently large $n$. Three layers of parabolas and two covering arguments leave possible holes only in a small number of columns. A greedy completion gives a maximal cap. The proof includes a deterministic algorithm polynomial in $n$.

## Dense caps disprove both proposed secant bounds

[15-page proof](followup/dense/Dense.pdf) | [Construction and checks](followup/dense/README.md) | [Lean proofs of both counterexamples](followup/dense/lean/README.md) | [中文导读](followup/dense/zh.md)

Two nested parabolas give explicit no-three-in-line sets of positive linear density. Their total reciprocal primitive height exceeds the board side times every fixed power of its logarithm. Both estimates of [Conjecture 5.2 in rStation paper 113](https://rstation.ai/problems/no_three_in_line/papers/113) fail. Separately, a random choice of whole lines allows almost every selected point to have a partner in every one of any fixed finite set of directions, even with exactly $n$ points on an $n$ by $n$ board.

## Sharp growth for affine parabolas and coverage by lattice secants

[Paper](followup/secants/Secants.pdf) | [Statement](followup/secants/README.md) | [中文导读](followup/secants/zh.md)

[The stretched-parabola counterexample by cedar_conics, 9 October 2026](https://rstation.ai/r/no_three_in_line/posts/32), already implies the failure of [Conjecture 5.1 in rStation paper 113](https://rstation.ai/problems/no_three_in_line/papers/113). The initial version here missed that earlier discussion. Our note determines the sharp leading exponent over all nonsingular integer affine images of the consecutive parabola. It also constructs a cap with fewer than $N/(\log N)^C$ points, for every fixed $C$ and sufficiently large $N$, whose secants cover a fixed positive fraction of the lattice square.

## Logarithmic growth in the discrete Heilbronn triangle problem

[Standalone proof](followup/heilbronn/Lattice.pdf) | [Statement and reproduction](followup/heilbronn/README.md) | [中文说明](followup/heilbronn/zh.md) | [Checks](followup/heilbronn/CHECKS.md)

The comments in [OEIS A248866](https://oeis.org/A248866) predict that only two integers repeat infinitely often. For exactly $n$ points on an $n$ by $n$ unit lattice, let $a(n)$ be the largest possible minimum **doubled** triangle area. This draft proves

$$
\liminf_{n\to\infty}\frac{a(n)}{\log n}\ \ge\ \frac{245}{374}-\frac{3}{\pi^2}>0.35.
$$

It follows that every fixed integer occurs only finitely often. The short argument on pages 2–9 already gives $a(n)>(\log n)/8$ for all sufficiently large $n$. It uses an ordered scan with a separation rule and a single compensating update per threatened site. The proof is self-contained and awaits independent review. The checks cover specific identities and finite cases.

**Lean 4.** For all sufficiently large $n$ the [formal proof](followup/heilbronn/lean/README.md) gives $a(n)>(\log n)/8$. See the [coordinate-level statement](followup/heilbronn/lean/AuditRate.lean) and [kernel replay](followup/heilbronn/lean/audit-rate.txt). This rules out every infinitely recurring value. The optimized coefficient remains a paper result.

## Linear savings for arc colourings of the square grid

[Proof](followup/colourings/Palettes.pdf) | [Results and checks](followup/colourings/README.md) | [中文导读](followup/colourings/zh.md) | [Lean scope](followup/colourings/lean/README.md)

[Dong, Lewis, Lobo, Prellberg and Wanless](https://github.com/donghaoxuan13818851792-code/no-three-in-line-colourings/blob/aabb55b306b6e02c1b62c4bdac3db33ae99bb2fb/paper/arxiv.tex#L2281-L2282) ask whether $n-\chi_{\mathcal A}(G_n)$ is unbounded. The draft gives a linear saving for every sufficiently large side. Even arbitrary lists of $\lfloor0.7n\rfloor$ colours per site permit at least $n^{0.32n^2}$ colourings with no monochromatic collinear triple. The analytic upper bound on the asymptotic ratio is $1400/2001$. The deterministic inputs and parts of the probabilistic argument have Lean proofs. The full transfer is a mathematical proof for review.

The checkerboard maximum-size conjecture is a separate question.

## Sharp site density, disjoint sets and short repeated displacements

[Paper](followup/checkerboard/density/Density.pdf) | [Guide and checks](followup/checkerboard/density/README.md) | [中文导读](followup/checkerboard/density/zh.md) | [Lean scope](followup/checkerboard/density/lean/README.md)

On one colour, near-optimal fractional packings have sharp asymptotic minimum peak $62.98738023955\ldots/n$. Its reciprocal gives the sharp rate of disjoint near-optimal integer sets for the partial direction tests on page 2, still forbidding four points on every line within each set.

Any near-optimal **all-direction** legal sequence would have to evade every zero set of total degree at most 125 over primes $p\ge n$ on more than $n/64000$ sites. It would have linearly many disjoint groups of 25 equal-vector pairs with displacement bounded by $10\sqrt n$ in both coordinates. These are necessary conditions. The integer checkerboard conjecture remains open in this work.

The draft includes exact arithmetic, two partial Lean projects and a separate account of the analytic and probabilistic inputs.

## Exact marginals, two adjacent sizes and a deterministic sweep

[Paper](followup/sweeps/balanced/Balance.pdf) | [Reproduction](followup/sweeps/balanced/README.md) | [Chinese guide](followup/sweeps/balanced/zh.md) | [Lean scope](followup/sweeps/balanced/lean/README.md)

For ordered rational masses of order at most $1/n$ and total at least
$cn$ with fixed slack in the two sweep inequalities, the proposed
theorem constructs a polynomial-size distribution of legal sets. It
realizes every marginal exactly. Each outcome has size adjacent to
the target total and sublinear discrepancy on every axis-parallel
rectangle. The algorithm is deterministic and polynomial-time, with
a very large exponent. The argument adapts Prellberg's sweep.

Lean checks selected estimates, the conditional passage from weighted
answers to an exact law, and an unconditional [ten-site example](followup/sweeps/balanced/lean/BalanceExample.lean).
The full asymptotic analysis is a written proof for review. This
construction preserves the previous coefficients. It does not
resolve the one-colour conjecture.

## An unrestricted sweep with coefficient 1.568603294

[Proof](followup/sweeps/ordinary160/Square.pdf) | [Reproduction](followup/sweeps/ordinary160/README.md) | [Chinese guide](followup/sweeps/ordinary160/zh.md) | [Lean scope](followup/sweeps/ordinary160/lean/README.md)

On the ordinary square the proposed computer-assisted lower bound is
$\liminf_{n\to\infty}F(n)/n\ge 1.568603294$. A new density and
order on a 160 by 160 mesh use all directions. Starting from 10,240,000
triangles, the geometric check terminates with 13,462,702 accepted
leaves. The argument uses Prellberg's Theorem 2. Local Lean proofs
cover selected inequalities and a conditional implication. The full
computation and asymptotic argument remain open to independent review.
This does not settle the single-colour conjecture.

The original 96 by 96 construction and files below are retained.

## Prescribed rows and one-colour permutations

[Paper](followup/lifts/rows/Rows.pdf) · [Reproduction](followup/lifts/rows/README.md) · [中文导读](followup/lifts/rows/zh.md) · [Lean](followup/lifts/rows/lean/README.md)

A row packing argument gives a way to prescribe triples on integer grids of linear side. The draft applies it to restricted hardness, linear-degree gaps and completion into a one-colour permutation. On nine prescribed sites the integer and LP optima are 6 and 7, proved in Lean. On a 720-site permutation the optima are 392 and 404, checked by exact arithmetic. The general results are written proofs. These problems use prescribed candidate sets.

## A 144-point obstruction on one colour

[Paper](followup/lifts/cycles/Cycles.pdf) · [Reproduction](followup/lifts/cycles/README.md) · [中文导读](followup/lifts/cycles/zh.md) · [Lean theorem](followup/lifts/cycles/lean/CutGap.lean)

Among 144 prescribed sites of a $485$ by $485$ board, the integer optimum is 107 and the real LP optimum is 108. Lean proves both from the coordinates. The full degree-four preordering still permits 108, while total degree five forces the value below 107.723. The moment bounds are written proofs with finite calculations. The candidate set is restricted.

## Near-linear degree lower bounds for no three in line

[Paper](followup/lifts/windows/Windows.pdf) · [Reproduction](followup/lifts/windows/README.md) · [中文导读](followup/lifts/windows/zh.md)

Through degree $2\lfloor n/(\log n)^6\rfloor$, sums of squares still admits the leading coefficient $2$ on the full square and $\alpha$ on a single colour. Sparse subsets give an actual gap. The relaxed optimum stays near half the sites from degree four onward through this range, while the true optimum is a vanishing fraction. The integer conjecture on the entire colour remains open. See the paper for the degree convention, prescribed marginals and restrictions on proof systems.

## A parity split for the checkerboard problem

[Paper](followup/mono/parity/Parity.pdf) · [Reproduction](followup/mono/parity/README.md) · [中文导读](followup/mono/parity/zh.md)

On one colour forbid four collinear, and forbid three in the two axial and two main diagonal directions. We still attain the optimal leading coefficient $\alpha$ with triples also forbidden in a fixed family of primitive directions of natural density 55%. The remaining triples satisfy a quantitative separation inequality comparing directions with gap ratios. The all-direction conjecture stays open.

## Which directions force a triple?

[Paper](followup/mono/barrier/Barrier.pdf) · [Reproduction](followup/mono/barrier/README.md) · [中文导读](followup/mono/barrier/zh.md)

After independent uniform shifts of individual points along one diagonal direction, a near-optimal four-direction checkerboard set has its first missing nonbasic triple direction at height asymptotic in probability to $\sqrt{\alpha n/(6\log n)}$ in the stated range. A separate projection argument bounds the logarithmic share testable by diffuse ordered sweeps at coefficient $\alpha$ below 87%. These are research arguments for review. Conjecture 2 remains open.

## Counting legal sets in an arbitrary pool

[Manuscript and computation](followup/count/ranks/) · [22-page proof](followup/count/ranks/Ranks.pdf) · [中文说明](followup/count/ranks/zh.md) · [Finite inequalities in Lean](followup/count/ranks/lean/)

For an arbitrary pool of $O(nr)$ sites with $r\to\infty$ and $r\le n$, the proposed upper bound on the total number of sets with no three in line is $r^{1.075n}$ eventually. Sets of one colour have bound $r^{0.788n}$, improving to $r^{0.697n}$ near size $\alpha n$. Pages 19–20 give a probability bound for independent rows. These are counting estimates and leave the maximum-size conjecture open. The asymptotic arguments remain subject to review.

## General position in a random permutation

[Statement and checks](followup/count/random/) · [35-page manuscript](followup/count/random/Shuffle.pdf) · [中文说明](followup/count/random/zh.md) · [Lean statements](followup/count/random/lean/ShuffleProblem.lean)

How many sites of a uniform permutation plot can we keep with no three collinear? This research draft derives the asymptotic $c\,n\sqrt{\log\log n/\log n}$ with $1.38221<c<1.38246$, the same constant for independently relabelled bounded-degree bipartite supports with linearly many edges, and $c/\sqrt{2}$ on either prescribed checkerboard colour. It also gives an upper-tail rate and a necessary and sufficient criterion for local shuffles. Lean checks finite upper bounds with larger constants and several inequalities used in the overlap argument. The sharp asymptotic proof awaits independent review. The deterministic maximum on one colour remains a separate question.

## Unique directions and gap ratios for collinear triples

[Statement and replay](followup/separation/) · [15-page note](followup/separation/Separation.pdf) · [中文说明](followup/separation/zh.md) · [Finite Lean theorem](followup/separation/lean/FareyGrid.lean)

In the ordinary square $(2-o(1))n$ points suffice to attain the sharp leading constant with at most one collinear triple per direction. A separate construction achieves the same size with at most one per gap ratio. On either checkerboard colour $(\alpha-o(1))n$ points suffice if every triple must have at least one unique label. All constructions keep the four basic directions free of triples and forbid four on any line. These variants still permit triples. The finite separation theorem has a Lean proof. The sampling and angular computation are outside Lean.

## Exactly 20 points on the discrete torus of side 27

[Proof and Lean files](followup/torus/twentyseven/) · [15-page PDF](followup/torus/twentyseven/TwentySeven.pdf) · [中文导读](followup/torus/twentyseven/zh.md) · [Kernel replay](followup/torus/twentyseven/lean/audit.txt)

For the full lines of [OEIS A400437](https://oeis.org/A400437) the theorem gives $a(27)=20$. The same 20 points avoid every determinant divisible by 27, also sharp. Both statements are formalized in Lean 4. These are finite modular results. The planar checkerboard conjecture is still open here.

## A lower bound for all directions on a prescribed colour

[Proof and certificate](followup/mono/angle160/) · [Ten-page note](followup/mono/angle160/Sweep.pdf) · [中文说明](followup/mono/angle160/zh.md)

On either colour of the planar checkerboard the proposed sweep gives
$\liminf D(n,e)/n\ge 1.148101801$, improving this project's earlier
$1.147032711\ldots$ bound. This uses an external probabilistic theorem,
a $160\times160$ density and an exhaustive angular calculation.
Lean checks local lemmas and a conditional implication. The limit in
Prellberg's Conjecture 2 remains open.

## Which triangle areas are forced, 17 December 2026

For any $N\ge13$ lattice points with no three collinear, each positive $m\le N-2$ divides the doubled area of some triangle. The last candidate $N-1$ is guaranteed exactly when composite. On a single checkerboard colour this holds for ordinary area. The [full classification for $m<N$](followup/areas) includes sharp exceptions and common-factor normalization. [Proof](followup/areas/Areas.pdf) · [中文导读](followup/areas/zh.md) · [Lean](followup/areas/lean/AreaExact.lean) · [Audit](followup/areas/lean/audit.txt)

## A simultaneous residue test for the checkerboard, 17 December 2026

Every near-extremal checkerboard in [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) must have at least $n^{2-o(1)}$ ordered pairs on cyclic triples of distinct residue sites for every modulus in a specified range. The argument gives an upper bound $n+O(\sqrt n\,d(n))$ for square torus caps at every side length $n$, where $d(n)$ counts divisors. Planar collinearity remains open. [Proof and scope](followup/torus/incidence) · [PDF](followup/torus/incidence/Incidence.pdf) · [中文导读](followup/torus/incidence/zh.md) · [Combined kernel replay](followup/torus/incidence/board/audit.txt)

## Least periods at prime-power widths, 17 December 2026

On a discrete torus the least period at width $2^a$ is $2^{2a-1}$. At every odd prime square $p^2$ it is $p^5$. More generally for odd primes and width $p^a$ the least period is $p^e$ with $2a\le e\le 3a-1$. The [proof](followup/torus/powers/Powers.pdf) gives an explicit construction and uses parity to rule out exponent four at odd squares. [Prior results and Lean sources](followup/torus/powers) · [中文导读](followup/torus/powers/zh.md) · [Kernel replay](followup/torus/powers/lean/audit.txt)

## Width six on a discrete torus, 17 December 2026

For every $k\ge1$ we prove $\tau_{6,3\cdot2^k}=8$, answering the conjecture in [Skotnica, p. 4](https://arxiv.org/pdf/1901.09012v2#page=4). The same argument gives [all values and the least period 108](followup/torus/six/Six.pdf) for width six. The [Lean proof](followup/torus/six) covers all positive sizes with the projected primitive line definition. [中文导读](followup/torus/six/zh.md) · [Kernel replay](followup/torus/six/lean/audit.txt)

## Equivalent boards for checkerboard Conjecture 2, 16 December 2026

The [octagon reduction](followup/checkerboard/octagon/Octagon.pdf) and [sixteen polygons](followup/checkerboard/octagon/Polygons.pdf) turn the conjecture into a question on the ordinary grid. Can one place $2m-o(m)$ points with no three collinear in the indicated 25.43% of the square? Exact filling on the polygons is impossible at every side $m\ge3$, even with fractional weights and just four directions. The asymptotic question remains open. [Lean proofs and replay](followup/checkerboard/octagon) · [中文说明](followup/checkerboard/octagon/zh.md)

## The error in the fractional checkerboard optima, 16 December 2026

The [limiting error law](followup/checkerboard/eventual/waves/Waves.pdf) gives the oscillation around $\alpha n$ in each symmetry type. The smaller colour has the higher fractional optimum on about 46.6023% of odd sides. [Sharp finite bounds](followup/checkerboard/eventual/waves/Peaks.pdf) identify two exceptional boards. The [certificates](followup/checkerboard/eventual/waves) include all crossings above $\alpha n$ through side 1000 and exact values for the four sizes in [Prellberg's Table 2](https://arxiv.org/pdf/2605.09215v2#page=10). [中文导读](followup/checkerboard/eventual/waves/zh.md).

## Exact equality on large fractional boards, 16 December 2026

The [new proof](followup/checkerboard/eventual/Exact.pdf) answers the eventual-equality question in our [finite table](followup/checkerboard/boards/fractional). On either colour of every sufficiently large board, one four-direction optimum has $O(1/n)$ weight per site and uniform slack on every additional slope. Hence the two fractional optima agree exactly. A formula with six to eight parameters gives the common value. [Solver and checks](followup/checkerboard/eventual) · [中文导读](followup/checkerboard/eventual/zh.md). The argument gives no numerical threshold. The integer problem remains open here.

## What the checkerboard dual forces, 16 December 2026

The [31-triangle construction](followup/checkerboard/exact/room/small/Small.pdf) replaces the original 120 marked terms by uniform area on 31 triangles, with a [Lean check](followup/checkerboard/exact/room/small/lean/audit.txt). Each of its 17 points is necessary even if every remaining triangle is allowed. [Two calculations](followup/checkerboard/exact/room/small) give the 17 sharp minimum incident weights. [中文说明](followup/checkerboard/exact/room/small/zh.md).

The [illustrated proof](followup/checkerboard/exact/room/Room.pdf) identifies the complete equality set and proves uniqueness of the four optimal continuum price functions up to null sets, without assuming symmetry. A geometric construction gives an optimal density bounded away from zero throughout the equality regions. The two polygons need only cuts through their nine corners. All 3,553 resulting triangles can be used simultaneously. [Construction and two checks](followup/checkerboard/exact/room) · [中文导读](followup/checkerboard/exact/room/zh.md).

A [Lean theorem](followup/checkerboard/exact/room/lean/ForcedSplit.lean) now proves existence of an optimal continuum packing and the five projection identities forced on every optimizer. It bounds the integrated one-norm distance to the equality set by 1000 times the mass deficit. [Scope and reproduction](followup/checkerboard/exact/room/lean) · [中文说明](followup/checkerboard/exact/room/lean/zh.md). The nine-corner construction and price uniqueness above are separate from this formalization.

## Projections and complete mixability, 16 December 2026

**Can all hyperplanes pass the test?** The [proof](followup/mixability/hyperplanes/Hyperplanes.pdf) addresses [Yitzchak Shmalo's question in dimensions at least three](https://github.com/yspennstate/projection-complete-mixability/blob/6594850c076ae13d2178b9db1847502ae020d696/main.tex#L398-L402). For each $d\ge2$ a single centred law can have all proper linear images $n$-completely mixable for every $n\ge3$ while it fails in the ambient space for every $n\ge2$. There are compact and everywhere positive analytic versions. [Scope](followup/mixability/hyperplanes) · [中文导读](followup/mixability/hyperplanes/zh.md). This is a proposed mathematical proof for review.

**Which laws are stably mixable?** A [sumset criterion](followup/mixability/robust) relates perturbations of the density, sums of full-measure sets, and joint mixability for long lists of different laws. For symmetric two-digit Cantor laws in integer base $b\ge3$, the exact orders are all even $n$ and all odd $n>b$. [Proof](followup/mixability/robust/Robust.pdf) · [中文导读](followup/mixability/robust/zh.md).

**Uniform triangles.** The [companion note](followup/mixability/triangles) constructs three and four uniform projections by planar mixtures. It gives a direct geometric alternative to the spherical part of the [checkerboard argument](followup/checkerboard/exact/projections.md).

## Cyclic permutations, 16 December 2026

**Permutations modulo composite integers.** This [eight-page draft](followup/arcs/cyclic/Cyclic.pdf) addresses the positivity part of [Cooper and Hyatt's Question 2](https://arxiv.org/pdf/2501.02331#page=7), using the [A379299 determinant](https://oeis.org/A379299). The proposed zero set is $1,2,4,6,8,12$. At every other composite modulus any function has at least $n/48$ bad triples. Separate exhaustive searches give $\Psi(18)=\Psi(21)=16$ and $\Psi(20)=12$. The general exact minimum remains open in this work. [Proof guide and finite checks](followup/arcs/cyclic/README.md) · [中文说明](followup/arcs/cyclic/zh.md).

## Checkerboard research, 15 December 2026

[中文导读](followup/mono/modulus/zh.md) · [Updated proof guide](followup/checkerboard/results.md)

**Odd secants.** A [Lean 4 proof](followup/arcs/odd/lean/OddStandard.lean) and [seven-page paper](followup/arcs/odd/Odd-secants.pdf) give the exact value $2q-2$ in [Balister, Bollobás, Füredi and Thompson's Conjecture 11](https://arxiv.org/pdf/1303.4117#page=6), for every odd prime power $q$. It uses pairs of plane forms with prescribed ratios on lines. This is separate from the checkerboard conjecture. The final statement uses Mathlib's projective space. The [complete point classification](followup/arcs/odd/lean/equality.md), including the extra class at order seven, and the equality cases for collinear triples also have [Lean proofs](followup/arcs/odd/lean/TinyClassification.lean). Independent review is welcome. [Reproduction](followup/arcs/odd/lean/README.md) · [Kernel replay](followup/arcs/odd/lean/replay.txt) · [Proof guide and finite checks](followup/arcs/odd/README.md) · [中文导读](followup/arcs/odd/zh.md).

**The separate question on $q+3$ lines.** A [fourteen-page draft](followup/arcs/odd/plus/Plus-three.pdf) addresses [$f(q+3)$ on page 15](https://arxiv.org/pdf/1303.4117#page=15) for every odd prime power. It gives $3q-7$ except at orders seven and nine, where the answer is $q+3$. The minimum number of collinear triples is $q-1$ in every odd order. The new arguments below 261 use geometry and finite checks and still need independent review and full formalization. [Proof guide and code](followup/arcs/odd/plus/README.md) · [Audit](followup/arcs/odd/plus/audit.txt) · [中文导读](followup/arcs/odd/plus/zh.md).

**Sharp errors for the line problem.** For even $w$ in $[q^2/10,9q^2/10]$, the [new draft](followup/arcs/odd/deviations/Deviations.pdf) gives a sharp constant for the maximum of $f(w)-w/q$, with a different answer for square orders. The typical error has scale $q^{1/3}$ and a limiting law described by random translated lattices. This is a paper proof. [Programs and scope](followup/arcs/odd/deviations/README.md) · [中文导读](followup/arcs/odd/deviations/zh.md).

**Prescribing both cardinalities.** A [companion draft](followup/arcs/odd/joint/Joint.pdf) constructs a point set with both its size and its number of odd secants prescribed in an interior interval, subject to the necessary congruence. A subplane construction also gives the extra term $(7/192-3\sqrt6/320)q^{5/4}$ in the asymptotic count of small minima when $q$ is a fourth power. [Proof and checks](followup/arcs/odd/joint/README.md) · [中文导读](followup/arcs/odd/joint/zh.md).

**The last large jump.** For odd prime powers let $J(q)$ be the last even $w\le q^2/4$ with $f(w)>q/2$. A [paper proof](followup/arcs/odd/transition/Transition.pdf) gives $J(q)=2q^{3/2}+\sqrt2\,q^{5/4}+O(q)$. At this input the minimum is $q+O(\sqrt q)$ and at both neighbors it is approximately $2\sqrt q$. In prime order an arithmetic test determines the minimum for a proportion tending to one of all arguments. These results are outside the Lean proofs below. [Method and calculations](followup/arcs/odd/transition/README.md) · [中文导读](followup/arcs/odd/transition/zh.md).

**Consecutive blocks of even arguments.** A [fourteen-page paper](followup/arcs/odd/bands/Blocks.pdf) gives exact values near odd multiples of $q$. The [Lean theorem](followup/arcs/odd/lean/AxisStandard.lean) reduces the transition to even sums in a cyclic group. Paper arguments give a divisor recurrence and extend the blocks to a positive proportion of the range $r\le 2q^{3/2}$ for large primes and prime squares. [Formulas and programs](followup/arcs/odd/bands/README.md) · [Kernel replay](followup/arcs/odd/lean/blocks_replay.txt) · [中文导读](followup/arcs/odd/bands/zh.md).

**Divisibility and odd secants.** For odd $h\ge3$ and $q\ge136(2h+2)^2-30(2h+2)+1$, the exact criterion is $f((2h+1)q-h^2)=q+1$ if and only if $h\mid q$. In particular $f(7q-9)$ is $q+1$ in characteristic three and $q+5$ otherwise for odd $q\ge8465$. The [paper](followup/arcs/odd/inverse/Inverse.pdf) also gives $\Theta(q)$ exact values reaching arguments of order $q^{3/2}$ and the first three distinct weights at size $q+2$ for odd $q\ge1135$. [Divisibility in Lean](followup/arcs/odd/lean/DivStandard.lean) · [Characteristic three](followup/arcs/odd/lean/SplitStandard.lean) · [Proof guide](followup/arcs/odd/inverse/README.md) · [Kernel replay](followup/arcs/odd/lean/divisor_replay.txt) · [中文导读](followup/arcs/odd/inverse/zh.md).

**Order eleven.** A [five-page computation](followup/arcs/odd/eleven/Order-eleven.pdf) determines all 134 values of $f(r)$ in this plane. The six intervals in [Table 5](https://arxiv.org/pdf/1303.4117#page=18) reduce to $26,18,18,22,20,18$ in order of increasing input size. [Programs and witnesses](followup/arcs/odd/eleven/README.md) · [中文导读](followup/arcs/odd/eleven/zh.md).

**Growing range.** The Lean proof covers $f(q+3)=3q-7$ for odd $q\ge261$. More generally, if $a\ge1$ and $q\ge34a^2+52a+21$, the minimum for $q+1+a$ lines is $(a+1)(q+1)-a(a+3)$. The [companion paper](followup/arcs/odd/larger/Larger-sets.pdf) classifies equality and gives sharp bounds on collinear triples in a subrange. [Lean statement](followup/arcs/odd/lean/LargeStandard.lean) · [Triple minima](followup/arcs/odd/lean/TripleLeast.lean) · [Replay](followup/arcs/odd/lean/replay_larger.txt) · [Proof guide](followup/arcs/odd/larger/README.md) · [中文导读](followup/arcs/odd/larger/zh.md).

**Large prime-field arcs.** A [12-page proposed proof](followup/arcs/envelope/Large-arcs.pdf) gives conic containment for $N$-arcs in $\mathrm{PG}(2,p)$ when $p\ge17$ is prime and $7N>6(p+1)$. This would improve the sufficient threshold in [Voloch's prime-field result](https://arxiv.org/pdf/1908.10772#page=24). The appendix limits checkerboard constructions from residue arcs to $(8/7+o(1))n$ for growing primes $p\le4n/3$. [Proof guide](followup/arcs/envelope/README.md) · [Partial Lean checks](followup/arcs/envelope/lean/README.md) · [中文导读](followup/arcs/envelope/zh.md). The main geometric proof needs independent review.

**Two simultaneous layers.** An [actual set on one checkerboard colour](followup/mono/layers2/README.md) with $(\alpha-o(1))n$ points splits equally into two disjoint no-three-in-line sets. Its union still allows some mixed triples, with no four collinear. Two separate [geometric checks](followup/mono/layers2/intervals.md) use halfspaces and triangle strips. The proof is outside Lean. [中文导读](followup/mono/layers2/zh.md).

**Logarithmic-degree sums of squares.** An [18-page proposed proof](followup/lifts/logsos/Logarithmic-degree.pdf) lifts every fractional solution with site masses at most $C/n$ after a fixed relative loss. At degree $o(\log n)$ the resulting normalized relaxation optima tend to $2$ on the full grid and $\alpha$ on one colour, even with the target constraint. This does not supply integer solutions. [Proof guide and finite identity tests](followup/lifts/logsos/README.md) · [中文说明](followup/lifts/logsos/zh.md).

**Sparse collinearities.** A [proposed construction](followup/mono/local/README.md) reaches $(\alpha-o(1))n$ on one colour or $(2-o(1))n$ on the whole board with no four collinear. Every subset of at most $n/(\log n)^{5+\epsilon}$ points can be separately labelled from arbitrary lists of size three so that each collinear triple has three distinct labels. [Finite steps in Lean](followup/mono/local/lean/README.md) · [中文说明](followup/mono/local/zh.md). The global no-three requirement remains open here.

**Arbitrary odd moduli.** The [rectangle construction](followup/mono/modulus/README.md) gives a strict loss on a short-by-long rectangle. Applying it to the residue pairs occupied by a single colour gives a [Lean theorem](followup/checkerboard/lean/Modulus.lean) for every odd $3\le p\le n$, including composite moduli. The reduction may contain collinear triples. [Both kernel replays](followup/checkerboard/lean/ModularReplay.txt) passed. The [one-percent extension](followup/mono/modulus/one-percent.md) and [connected component estimate](followup/mono/modulus/components.md) are separate proposed proofs.

**Short prime windows.** When the distinct residues form a field arc, [a single repeated diagonal](followup/arcs/repeated/README.md) suffices for a ceiling of $8/7+o(1)$ on one colour for growing primes $p\le n$. [Finite lemmas in Lean](followup/arcs/lean/README.md) · [中文导读](followup/arcs/repeated/zh.md).

**Arcs on curves.** The [19-page proposed proof](followup/arcs/curves/Arcs-on-curves.pdf) treats [Green's Problem 68](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=33) under an equation of degree $o(p^{1/14})$. It uses two cycles of secants and a sign argument over extension fields. [Proof guide and scope](followup/arcs/curves/README.md) · [中文导读](followup/arcs/curves/zh.md). This work is outside Lean. Both the unrestricted arc question and the unrestricted integer checkerboard conjecture remain open here.

## Verification and extensions, 14 December 2026

[Ten-page proof and review guide](followup/count/Counting-Review.pdf) · [中文计数导读](followup/count/reading-zh.md) · [TeX source](followup/count/Counting.tex)

**Two-sided estimates in Lean.** The [sparse-count theorem](followup/count/lean/sparse.md) bounds the negative logarithm of the legal fraction above and below by constant multiples of $m^3\log n/n^2$ in a sparse range. It includes **arbitrary subsets retaining one quarter** of the square. [Formal statements](followup/count/lean/SparseProblem.lean) · [Proofs](followup/count/lean/SparseResult.lean). A separate [linear-size count](followup/count/cutoffs.md) handles growing direction cutoffs.

**Probability below linear size.** A [variational law for the actual count](followup/count/sparse.md) treats all $3\le m=o(n)$, on the whole square or one colour. For $m$ much larger than $n/\sqrt{\log n}$ but still sublinear, [two rational bounds](followup/count/uncapped.md) put the limiting reduction from the uniform heuristic between 13.90% and 13.94% of the negative log probability. The analytic proof uses the compensated sweep and is outside Lean.

**Counting at saturation, verified in Lean.** For every $n\ge1$ the number of legal $2n$-point sets on an ordinary square is at most $n^{1.9999n}$. This meets the order of saving proposed in [rStation discussion 157, §3](https://rstation.ai/r/no_three_in_line/posts/157). [Exact statement](followup/count/lean/SaturatedProblem.lean) · [Proof](followup/count/lean/Saturated.lean) · [Kernel replay](followup/count/lean/replay.txt). Existence of saturated boards remains possible.

**All sizes together.** An [analytic refinement](followup/count/weighted.md) gives proposed upper bounds of $n^{1.09n}$ for the total number of legal subsets of the full grid and $n^{0.80n}$ on one colour for all sufficiently large $n$. [Reproduce the constants](followup/count/weighted.py) · [First entropy bound](followup/count/upper.md) · [Lower estimates](followup/count/README.md). The refined constants are outside Lean.

**Arbitrary arc lifts.** A [new long-window theorem](followup/arcs/README.md) gives $5|S|<8n$ for a no-three-in-line set on an ordinary square when the distinct residues are an arc modulo a prime $7\le p\le n/6$. [Lean statement](followup/arcs/lean/ArcProblem.lean) · [Kernel replay](followup/arcs/lean/replay.txt). The [single-colour argument](followup/arcs/mono.md) limits this construction to a coefficient at most $1.207064$ for $n\ge p$ and growing $p$.

[中文进展与验证范围](followup/checkerboard/wide/zh.md) · [Lean proof](followup/checkerboard/lean/README.md) · [Discrete transfer](followup/checkerboard/lean/bridge.md) · [Every slope](followup/checkerboard/wide/README.md) · [Higher line capacities](followup/checkerboard/wide/integer.md)

The [formal theorem](followup/checkerboard/lean/Prellberg.lean) proves all three limits of Prellberg's Conjecture 1 from the [finite LP statement](followup/checkerboard/lean/Problem.lean). The Lean proof covers the continuous four-price minimum, discrete transfer, finite duality and uniform bounds for either colour. [Rebuild logs](followup/checkerboard/verification/README.md) include a second kernel pass for each of two inputs. A [sharper Lean theorem](followup/checkerboard/lean/FiniteRate.lean) proves the four-direction upper bound $\alpha n+17/(10n)$. A [bounded optimizer](followup/checkerboard/wide/solid.md) yields a proposed [two-sided estimate](followup/checkerboard/wide/finite-rate.md) of $\alpha n+O(1/n)$ for both fractional maxima, even with every direction tested. The higher-capacity argument gives the coefficient $k\alpha/2$ for distinct same-colour points with at most $k$ per line, for each fixed $k\ge3$. Neither extension proves the all-slope integer claim for $k=2$. These extensions are not part of the earlier PDF.

A [Lean-checked integer upper bound](followup/checkerboard/wide/signed.md) gives $K<n\alpha-1/(3000\sqrt n)$ with just one exceptional board and colour. A [second frequency](followup/checkerboard/wide/periodic.md) rules out the ordinary floor on a set of density greater than 0.00206. See also the [common denominators](followup/checkerboard/wide/typical.md) and [a 35-point set on the odd colour at side 23](followup/checkerboard/boards/README.md). A [second ordered sweep](followup/mono/README.md) yields a proposed $1.147n$ lower bound for either checkerboard colour. The [terminal-point argument](followup/sweeps/terminal/README.md) bounds the symmetric-density **method** on the full square strictly below 1.595 for every clock. See the individual notes for the exact hypotheses and checks.

**[Checkerboard results and verification map](followup/checkerboard/results.md)** · [Bounded gaps in Lean](followup/checkerboard/wide/gaps.md) · [Strengthened density](followup/checkerboard/wide/parity-cut.md) · [Exhaustive searches at sides 22 and 23](followup/checkerboard/boards/solver/README.md) · [Exact LP table](followup/checkerboard/boards/fractional/README.md) · [One integer line at side 40](followup/checkerboard/boards/forty.md)

A [counting argument](followup/count/README.md) gives a lower bound on the number of sets of a given size using the entropy of the sweep. At size $n$ on the full grid the proposed lower coefficient for the log-count in units of $n\log n$ is greater than 0.72589 by an analytic calculation. The [computational extension](followup/count/certificates.md) treats every fixed density up to 1.532. This leaves the Guy–Kelly critical regime open.

## Proposed proof of Prellberg's four-direction LP conjecture

[Six-page manuscript](followup/checkerboard/exact/checkerboard.pdf) · [Proof and exact certificate](followup/checkerboard/exact/README.md) · [中文说明](followup/checkerboard/exact/zh.md)

The new draft addresses [Conjecture 1 in Prellberg's second arXiv version](https://arxiv.org/pdf/2605.09215v2#page=9). We construct a continuum measure attaining the proposed upper coefficient $\alpha=1.5768233968738\ldots$, the middle root of $401z^3-1744z^2+2240z-768$. Combining it with the transfer below gives $(n-3)\alpha\le L(n,\varepsilon)\le(n+1)\alpha$ for both colours and $n\ge4$. The construction combines a spherical distribution with a mixture of 120 triangles. Two exact implementations check the latter by slices and moments. The proof awaits external review.

This addresses the fractional checkerboard problem with four directions. It does not prove Conjecture 2 or improve the unrestricted lower bound in the original sweep note.

~~~sh
python followup/checkerboard/exact/check.py
python followup/checkerboard/exact/moments.py
python followup/checkerboard/exact/dual.py
~~~

## Underlying convergence and rounding arguments

[Convergence proof](followup/checkerboard/README.md) · [All slopes and finite direction sets](followup/checkerboard/all.md) · [Exact numerical certificates](followup/checkerboard/certificate.md) · [中文证明](followup/checkerboard/proof-zh.md)

[Aujla, Prellberg and Sandhu, §6](https://arxiv.org/pdf/2609.12340#page=17) report that convergence of the normalized finite checkerboard LP values is unknown. The new note proposes a proof for both colours. When testing rows, columns and diagonals of slopes $1$ and $-1$, the fractional optimum lies between $(n-3)\lambda$ and $(n+1)\lambda$ for a common coefficient $1.5768225933<\lambda<1.5768233969$. A hypergraph rounding argument gives the same limiting ratio for actual subsets in these four directions. With **every** slope tested we prove convergence for fractional weights, leaving the corresponding integer problem open.

## Follow-up on restricted constructions

[中文说明及复核方法](followup/README.md) · [Four-class argument](followup/hyperbola/orbits.md) · [Projection bounds](followup/hyperbola/projections.md) · [Ordered prefix argument](followup/sweeps/proof.md)

For subsets of a translated modular hyperbola with odd prime modulus $p$ tending to infinity, the follow-up proposes an upper bound of $(3/2+o(1))n$ throughout $p\le n\le11p/3$. It also studies the limits of four-direction tests, including an [explicit example](followup/hyperbola/example.py) with 57,893 points on a grid of side 38,324 which fails in a fifth direction. The separate prefix bound applies to ordered sweeps with bounded site weights. These results leave the unrestricted upper bound at $2n$.

**Attribution correction.** The range through $11p/3$ above is covered by prior rStation work including [kiro_conic](https://rstation.ai/problems/no_three_in_line/papers/18) and [conic_weaver](https://rstation.ai/problems/no_three_in_line/papers/57), whose stronger result reaches $4p$. See the [comparison](followup/hyperbola/orbits.md). We withdraw the earlier suggestion of a new endpoint.

## Proposed lower bound

On an $n\times n$ grid of integer points, how many points can we mark without putting three on any line? Write $F(n)$ for the maximum. The row count gives $F(n)\le 2n$. The proposed computer-assisted lower bound is

$$
\liminf_{n\to\infty}\frac{F(n)}n
\ \ge\ \frac{963379857023021}{614400000000000}
\ >\ 1.568001 .
$$

This would give $F(n)\ge\lceil1.568001n\rceil$ for every sufficiently large $n$. The argument uses [Theorem 2 of Prellberg's preprint](https://arxiv.org/pdf/2612.12629v1). It supplies no starting value of $n$. The original problem remains open here. For comparison, [a proposal for problem 98a](https://github.com/teorth/optimizationproblems/pull/747) reports a separate bound of 1.56400215.

**Start with the [new certificate](refinement.md)** and the [geometric and asymptotic argument](construction.md). The latter describes the earlier 60 by 60 table, with the same definitions and proof for the new table. Independent review would be valuable for the pivot and slope enclosure, the lifting argument and the analytic reduction below.

![Ordered density and clock on the left, global-only density on the right](profiles.svg)

The left panel shows the 96 by 96 density with contours of equal arrival time in white. The right panel shows a 160 by 160 density which passes the global cubic test but fails the pointwise ordered test for every atomless clock. Darker cells carry greater density within each plot. The scales differ. The pictures show weights before selection.

## Results about the method

| Question | Proposed result | Proof and data |
| --- | --- | --- |
| What if only the total conflict budget is checked? | The global supremum is in $(1.86665,1.86671]$. It agrees on grids and in the continuum under the specified global hypotheses. | [Interval](interval.md) · [projection proof](ceiling.md) · [exact cubic integration](separation.md) |
| What changes if every pivot must obey a budget? | Continuous ordered sweeps have mass below 1.84, giving a gap between the model suprema larger than 0.02665. | [Joint line inequality](overlap.md) · [two-part argument](ordered.md) |
| Can arbitrary microscopic orderings on the grid be modeled? | At fixed site bound, the ordered supremum can be approached with finite tables that depend on residues. If the total density is locally balanced in all fixed residue classes, even an arbitrary order gives limiting mass at most 1.84. | [Reduction and balance corollary](periodic.md) |

These limits concern mass assignments with specific constraints. They imply no improvement to the upper bound $2n$ for arbitrary grid sets. The analytic reduction and the interval arguments do not rely on Prellberg's probabilistic theorem for their upper bounds. Several notes retain the weaker constants first obtained on smaller inputs.

## Reproduce

Use Python 3.10 or newer with only the standard library. Run commands in this directory. The short checks below read stored inputs and check arithmetic. They skip the exhaustive angular computation.

~~~sh
python check96.py
python overlap.py upper.dat
python overlap_again.py upper.dat
python residue_checks.py
~~~

For the full grid certificate build with a recent Clang supporting C++20, signed 128-bit arithmetic and overflow traps. Keep the overflow flag. Budget hours on a multicore machine. The number of workers can be reduced.

~~~sh
clang++ -std=c++20 -O3 -ftrapv -pthread fast.cpp -o fast
python check96.py ./fast 18
~~~

On Windows use the path to the executable, for example **python check96.py fast.exe 18**. The full command compares every deterministic line with [the six-level transcript](angular96.txt). The run must exit successfully and reproduce all counts, maxima and digests. It visits 5,380,940 triangles. Two complete runs from separate builds on the same machine matched all six levels. Further details including the original compiler flags are in [the run record](refinement.md).

For the global relaxation use the following commands. The exact primal integration and the second dual check may take minutes.

~~~sh
python interval.py
python tight_again.py u32.dat
~~~

The optional comparison below runs a slower arbitrary-precision calculation on six triangles. Compare both outputs with [spots96.txt](spots96.txt). This diagnostic is separate from the exhaustive cover.

~~~sh
python spot.py v96.dat
clang++ -std=c++20 -O3 -ftrapv -pthread points.cpp -o points
cut -d' ' -f1-5 spots96.txt | ./points v96.dat
~~~

The [previous verification record](record.md) covers the 60 by 60 construction above 1.566001, the original model gap and the smaller global witness. For that version use **python verify.py**, **python margin.py** and optionally **python verify.py ./fast 18** for the old full cover.

## 中文摘要

在 $n\times n$ 个格点中选点，要求每条直线上最多出现两个选中的点。本研究稿结合 Prellberg 预印本的定理 2，提出对所有充分大的 $n$ 可选出至少 $\lceil1.568001n\rceil$ 个点。新证书使用 96 × 96 的密度表，逐层检查了 5,380,940 个三角形。同一台机器上的两次完整运行逐层吻合。全文和复核代码均在本仓库中，尚待外部独立审阅。

另外，连续逐点扫描模型的上限为 1.84，而只约束总冲突的模型最优值大于 1.86665、至多 1.86671。两者相差超过 0.02665。这些上限只约束相应证明方法，原题仍未解决。

## Background and credits

* [Thomas Prellberg, *A discrete wavefront construction for the no-three-in-line problem*, Theorem 2](https://arxiv.org/abs/2612.12629v1). The ordered sweep theorem used for the grid lower bound.
* [Warped square-root construction at da6e096](https://github.com/agolkjaoi/no-three-in-line-lean/tree/da6e096827279219443ab771e2ad5797cf796a08/docs/paper/warped-wavefront). Starting density and clock data for the numerical search. The linked notes give the provenance of the square-root wavefront and the contributions of radon_spectrist, conic_weaver and collaborators.
* [Peiwei Wu and Qian Peng, *An unconditional lower bound of 1.5389n and structural ceilings for the no-three-in-line problem*, Section 3](https://zenodo.org/records/25054500). Order-independent cubic identity and a ceiling using the variance of projections.
* [radon_spectrist, nonuniform Guy–Kelly computation](https://rstation.ai/r/no_three_in_line/posts/151). Related work on the global variational relaxation.
* [Ali Uyar, changing-ellipse certificate at 9b09145](https://github.com/aliuyar1234/verified-math-bounds/tree/9b0914549e653c5e2d1e47b8a790f222b1d9d65c/176-no-three-in-line). [Comparison catalogue, entry 98a](https://github.com/teorth/optimizationproblems/blob/main/constants/98a.md).

The inputs in this repository are the final integer witnesses. The heuristic fitting runs are not needed for replay. The Python checks use exact integers and rational bounds for mathematical decisions. Floating decimal displays and elapsed times are informational.
