# A Lean power saving for counting no-three-in-line sets

[All-sizes statement](SaturatedProblem.lean) · [Grid determinant](GridProblem.lean) · [Final proof](Saturated.lean) · [Clean build and replay](replay.txt) · [Companion analytic bound](../upper.md)

**Two-sided estimates.** [Three further formal statements](SparseProblem.lean) give upper and lower bounds on the negative log probability of legality throughout a sparse range. They cover the full square, either colour and even arbitrary ground sets retaining at least a quarter of the grid. [Exact constants and proof map](sparse.md) · [Final proofs](SparseResult.lean). The latest clean build checks 29 modules. Its kernel pass replays 499 local declarations, with 20 named targets inspected for axiom dependencies. The earlier [ten-page review draft](../Counting-Review.pdf) links to the 19-module version it describes.

**Reveal.saturated_saving.** For **every** integer $n\ge1$, if $\Omega_n$ consists of all $2n$-point subsets of the $n$ by $n$ integer grid with no three collinear, then
$$
 |\Omega_n|^{10000}\le n^{19999 n}.
$$
Equivalently, $|\Omega_n|\le n^{1.9999n}$. This realizes the order of saving discussed in [§3 of rStation post 157](https://rstation.ai/r/no_three_in_line/posts/157). It leaves open whether saturated sets exist at arbitrarily large sizes.

**Reveal.power_saving.** Let $\log n\ge10^8$ and $n\le m\le2n$. For every nonempty family $\mathcal A$ of $m$-element subsets of the $n\times n$ integer grid with all three-point determinants nonzero,
$$
 \log|\mathcal A|\ \le\ (m-n/10^6)\log n.
$$

This second statement applies at nonsaturated sizes too. For either theorem the logarithmic saving at saturation grows like $n\log n$, exceeding every fixed multiple of $n$.

The theorem is self-contained relative to Lean and Mathlib. Neither a lower-bound preprint nor a numerical table is an input. The sharper coefficient **1.09** on the full square belongs to a separate [analytic argument](../weighted.md). The Lean version uses a fixed cutoff, one sector of directions and coarse inequalities. It establishes a strict saving in the leading term. It also applies to subfamilies restricted to any colour, without exploiting parity.

## Proof map

* [UniformFamily](UniformFamily.lean) counts extensions of a prefix. [TwoDraws](TwoDraws.lean) proves that the two orders of revealing a pair have the same probability. [InfoLoss](InfoLoss.lean) proves the conditional entropy identity and two penalties. An impossible pair incurs the full independent probability. A pair with conditional probability below half its marginal incurs at least one twelfth of its independent probability.
* [Average](Average.lean) iterates the conditional expectation, including the exact entropy chain rule for sampling without replacement. [Marked](Marked.lean) identifies the contribution of the last exposed site with the average over the prefix by an adjacent swap.
* [LineRisk](LineRisk.lean) bounds the collision probability on one line. [Atlas](Atlas.lean) combines these inequalities using the fact that a pair cannot be charged on two different lines. [Blocked](Blocked.lean) proves the complementary inequality from absence of collinear triples.
* [RevealDrop](RevealDrop.lean) shows that if the conditional entropy is still high, many sites are light and two successive information losses must pay for the risk. [TotalDrop](TotalDrop.lean) sums those inequalities up to the midpoint. [FamilyCount](FamilyCount.lean) subtracts the entropy of the ordering.
* [PrimitiveBoxes](PrimitiveBoxes.lean) finds at least $3R^2/16$ positive coprime pairs with maximum in $(R/4,R]$ for $R=4,16,\ldots$. [GridLines](GridLines.lean) forms lines of those normals, proves pair uniqueness and derives capacity from the integer determinant. [LinePrices](LinePrices.lean) verifies their weights $1/(4nR)$. [RevealMain](RevealMain.lean) takes $\lfloor(\log n)/3\rfloor$ scales and discharges all size and parameter conditions.
* [TwoInEach](TwoInEach.lean) counts the choices of two sites per row. [Saturated](Saturated.lean) combines this estimate for $\log n\le5500$ with the information bound applied through step $n$ at larger sizes. The final statement uses only natural numbers.

## Reproduce

With Lean 4.19.0, matching Mathlib and Python 3.10+, in this directory, use

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

With compiled Mathlib and its dependencies already on LEAN_PATH, the last command can be run without the "lake env" prefix. [verify.py](verify.py) copies only the local source files to a fresh temporary directory, rebuilds them and runs [KernelReview.lean](KernelReview.lean). That program loads the library imports alone, rejects local axioms, and replays the local safe declarations with Lean's kernel. It checks the five main theorem types against their statement constants and inspects the axiom dependencies of the named results. Compiler-generated unsafe or partial auxiliaries are counted separately. Kernel replay is an additional check using the same Lean kernel.

The statement quantifies over families of finite sets of pairs of bounded natural numbers. In particular the hypotheses concern neither probabilities nor an auxiliary choice of directions. As with any formal proof, the translation of the question into the [statement](GridProblem.lean) warrants human review.
