# A Lean proof of Prellberg’s checkerboard LP conjecture

**14 December 2026.** Formalization and code by OpenAI Codex in a user-directed research session. The proof uses Lean 4.19.0 and Mathlib v4.19.0. [Return to the checkerboard problem](../README.md) · [A guide to the discrete proof](bridge.md) · [中文说明](../wide/zh.md)

## Statement and scope

Compare the statement file [Problem.lean](Problem.lean), which imports only Mathlib, with the [LP on page 5](https://arxiv.org/pdf/2605.09215v2#page=5) and [Conjecture 1 on page 9](https://arxiv.org/pdf/2605.09215v2#page=9) of Thomas Prellberg's *No-three-in-line sets on the checkerboard grid*. The points are integer pairs $0\le x,y<n$ with $(x+y)\bmod 2=e$. The weights are nonnegative real numbers on that colour. Every level of $x,y,x+y,x-y$ has weight at most two. The optimization imposes no additional upper bound per site. Write $L(n,e)$ for its maximum.

**[Prellberg.conjecture_one](Prellberg.lean)** proves [Prellberg.conjectureOne](Problem.lean) without hypotheses. It gives a common limiting ratio $L(n,e)/n$ for odd boards of both colours and even boards of either colour, and identifies that ratio as the middle of the three distinct real roots of the stated cubic. The theorem **Prellberg.uniform_bound** in the same file proves attainment and

$$
  (n-3)z\le L(n,e)\le(n+1)z \quad (n\ge4,\ e=0,1).
$$

The additional theorem **[Prellberg.refined_upper](FiniteRate.lean)** proves $L(n,e)\le n z+17/(10n)$ for every $n\ge1$ and either colour. In particular the excess of the normalized ratio over its limit is bounded above by $1.7/n^2$. The stronger constants and the matching order of the lower error in [the finite-rate argument](../wide/finite-rate.md) are separate from the Lean proof.

The code also proves convergence for a varying choice of colour along any sequence of side lengths tending to infinity. The result concerns fractional weights in four directions. The [additional slopes](../wide/README.md) and [integer extension](../wide/integer.md) have separate arguments outside this formalization. Conjecture 2, for distinct points with no three collinear, remains open in this work. The identification with the published question is subject to human review.

## Integer results

[Conic.lean](Conic.lean) separately constructs $2p-2$ sites of either colour for each odd prime $p$ on a board of side $2p$. It proves that all triples of distinct sites have nonzero integer determinant. [Integral.lean](Integral.lean) takes the actual maximum over subsets of the original cells. It proves that $D_{\rm mono}(n,e)\ge n-2$ for both colours on arbitrarily large common sizes, and $D_{\rm mono}(n,e)\le n z+17/(10n)$ for every positive size. These integer theorems do not close the gap in Conjecture 2. The [explanation of the modular construction](../../mono/conic.md) includes further mathematical results outside Lean.

[IntegerGap.lean](IntegerGap.lean) proves the stronger bound $D_{\rm mono}(n,e)<nz-1/(3000\sqrt n)$ for all positive sizes except $(n,e)=(5,1)$, and the exact value 8 there. It gives the same strict inequality for arbitrary subsets satisfying the four line constraints. See [the proof guide](../wide/signed.md), [the multiplicity version](BillBound.lean) and [the common denominator bound](Denominator.lean).

The [finite boards](../boards/README.md) include a 35-point odd-colour set at side 23. [Board22](Board22.lean) proves $33\le D_{\rm mono}(22,e)\le34$ and [Board23](Board23.lean) proves $35\le D_{\rm mono}(23,e)\le36$ for both colours. Stronger computational exclusions are outside these formal statements.

[CircularCut.lean](CircularCut.lean) proves the periodic necessary inequality with a common denominator. [Syndetic.lean](Syndetic.lean) gives a simultaneous improvement on both colours somewhere in every block of 1,933 positive side lengths, and $D_{\rm mono}(1907,e)\le3006$. See [the finite covering argument](../wide/gaps.md). The two-residue density calculation uses additional arguments outside Lean.

[Board40.lean](Board40.lean) rules out mass 63 even if only one designated line total is required to be an integer. [Value40.lean](Value40.lean) proves $L_{\rm mono}(40,0)=10146/161$ and the strict comparison against its floor. [MoreBoards.lean](MoreBoards.lean) proves reflection symmetry at even sizes and checks three more all-direction constructions. [FourTables.lean](FourTables.lean) establishes exact **four-direction** integer maxima at five sizes. See the [scope table](../boards/README.md).

[RectangleGap.lean](RectangleGap.lean) transfers a $q$ by $q+1$ board to an odd square and proves a strict bound for each colour. [Modulus.lean](Modulus.lean) applies it to any odd $3\le p\le n$. With $q=\lfloor n/p\rfloor$ and $N$ distinct residue pairs, the upper bound is $\alpha n-p/(6000\sqrt{2q+2})+q\alpha(N-p)_+$. No finite-field arc condition is needed. See the [argument and module map](../../mono/modulus/README.md) and the [two replay excerpts](ModularReplay.txt) for this version. Each clean build checked 101 local modules and the axiom dependencies of 42 results, with 2,334 kernel declarations on the default data and 2,347 on the wide data. These replays check the same formal statements with the same Lean kernel. The stronger estimates in the linked research notes require separate review.

## Intermediate continuous theorem

[Board.square_optimum](Full.lean) proves there is a real number $z$ satisfying

$$
 401z^3-1744z^2+2240z-768=0,\qquad
 1.5768233968738<z<1.5768233968739
$$

which is the **attained minimum** of the sum of the four integrals of $A,B,C,D$ over $[-1,1]$. The four real-valued functions are continuous on the real line, nonnegative on that interval and satisfy

$$
 A(u)+B(v)+C((u+v)/2)+D((u-v)/2)\ge1
 \qquad(-1\le u,v\le1).
$$

The definitions are [SquareCover, ValidPrice and toll](Square.lean), and [squareCosts](Full.lean). Centering the unit square by $u=2U-1,\ v=2V-1$ turns the four forms into these coordinates, with all four density caps equal to one. The theorem does not assume symmetry of the prices.

The [discrete argument](bridge.md) applies this continuous result in both directions. The next 15 proof modules include the transfer, finite separation argument and limiting statements.

## Rebuild

[Local verification logs](../verification/README.md) include both clean builds.

Use a Lean installation managed by Elan and Python 3.10 or later. From this folder run

~~~sh
lake update
lake exe cache get
lake env python -B verify.py
lake env python -B verify.py --wide
~~~

The two verification commands also work directly with Lean 4.19.0 on PATH and the corresponding compiled Mathlib and dependencies on LEAN_PATH. This direct route was used in the local tests. Each check builds the project modules in a new temporary directory. The two inputs have separate builds. The default uses [120 triangles](../exact/triangles.txt). The second uses [133 triangles](../wide/wide.txt), replacing the encoded table and the two explicit length assertions only. This is the only varying numerical input. In both builds, fixed examples and the finite exclusions are checked by the kernel as well. No asserted outcome of a numerical LP or an external verifier is imported.

[encode.py](encode.py) clears denominators and changes basis from $w$ to $t=w-4$. Run **python -B encode.py --check** to compare the default witness with [Data.lean](Data.lean). Correctness of the main theorem is independent of trusting the encoding script. Lean verifies the actual list in the proof.

After compiling the 101 modules, the script also runs [KernelReview.lean](KernelReview.lean). It loads a library environment without the local project, rejects local safe axiom declarations and replays the project declarations using Lean's own kernel. It skips unsafe and partial declarations, which cannot justify a safe theorem. It checks the final theorem's type and requires the axiom dependencies of the 42 audited results to be exactly **propext**, **Classical.choice** and **Quot.sound**. This is a second pass with the same kernel and library. Use **--skip-replay** for compilation and axiom checks alone. All computations in [Finite.lean](Finite.lean) and the extra support check in [Support.lean](Support.lean) use kernel reduction. No native decision tactic or admitted proof is used.

## Proof structure

1. [Cubics](Cubics.lean), [Field](Field.lean), [Reduction](Reduction.lean) and [Aggregation](Aggregation.lean) implement arithmetic for $t^3+12t^2+24t-18=0$ and prove the divided-difference reduction. Exact divisions are checked by multiplying back. [Finite](Finite.lean) evaluates the resulting identities on the supplied list.
2. [Primal](Primal.lean), [Powers](Powers.lean) and [Moments](Moments.lean) prove positivity, nondegeneracy and the identities for **every** natural moment. [Slices](Slices.lean) and [Simplex](Simplex.lean) relate them to actual iterated integrals on the triangles. The barycentric weights are $x,s-x,1-s$ on $0\le x\le s\le1$ with density $6x$.
3. [Uniqueness](Uniqueness.lean) and [Mixture](Mixture.lean) use polynomial approximation on a compact interval to obtain the identities for every continuous test. [Parameters](Parameters.lean) isolates the cubic value of the objective.
4. [Segments](Segments.lean), [Middle](Middle.lean), [Support](Support.lean), [Prices](Prices.lean) and [Lower](Lower.lean) integrate any folded cover against the witness. The result is **Board.checkerboard_continuous_lower**.
5. [Dual](Dual.lean), [Cover](Cover.lean), [Costs](Costs.lean) and [Optimum](Optimum.lean) construct and verify attaining prices by polynomial inequalities and exact integration. This rederives the [Prellberg upper cover](https://arxiv.org/pdf/2605.09215v2#page=10) without invoking the Python subdivision of 31 cells. [Square](Square.lean) and [Full](Full.lean) prove the equivalence with the full four-price minimum by symmetrizing and unfolding.
6. [Problem](Problem.lean) records the original LP. [Window](Window.lean), [Tickets](Tickets.lean), [Rounding](Rounding.lean), [GridSites](GridSites.lean), [Sampling](Sampling.lean) and [GridLower](GridLower.lean) convert any finite cover into a continuous one. They integrate a coupled rounding rule to avoid losing the parity constraint.
7. [PriceSums](PriceSums.lean), [SampleCover](SampleCover.lean) and [GridUpper](GridUpper.lean) sample the continuous witness in the opposite direction, using disjoint translates of unit intervals to control total cost.
8. [Packing](Packing.lean) and [Separation](Separation.lean) prove the required finite duality by separating a compact convex image from a closed convex capacity region. [Checkerboard](Checkerboard.lean) proves attainment and squeezes the ratios. [Dictionary](Dictionary.lean) identifies the reindexed problem with the unscaled integer levels, including negative differences. [Prellberg](Prellberg.lean) proves the root ordering, finite bounds and three limits.
9. [Curvature](Curvature.lean) proves that the axial price is midpoint convex and that the unscaled diagonal price becomes midpoint convex on adding a square. [Midpoints](Midpoints.lean) integrates both inequalities over the unit intervals about sampled levels. [FiniteRate](FiniteRate.lean) uses the exact grid spacing to prove the refined bound.

## Four segments in place of the sphere

In the notation of [the original certificate](../exact/README.md) set $k=(1+p)/2$. In coordinates $(x,1-y)=(k+hU,k+hV)$ put mass $h/4$ uniformly on each of these four parameter segments.

| Start | End |
| --- | --- |
| $(-1,1)$ | $(0,1/2)$ |
| $(-1/2,1)$ | $(0,0)$ |
| $(-1,1)$ | $(-1/2,0)$ |
| $(-1,1/2)$ | $(0,0)$ |

The pooled $x,1-y$ projections supply unit density on $[c,d]$. The projection $x-y$ fills $[e,f]$ with unit density. The projection $x+y$ contributes density $1/3$ on each of $[1-2h,1-h/2]$ and $[1-3h/2,1]$. Both lie above $g$ and their overlap has density $2/3$. This gives a proof using only one-dimensional substitutions for the middle portion. The [all-slope witness](../wide/README.md) uses the original sphere because a segment puts its entire mass on a single line.
