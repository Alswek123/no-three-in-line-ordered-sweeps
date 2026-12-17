# Finite rank inequalities in Lean 4

Use Lean 4.19.0 with Mathlib at v4.19.0. With the dependencies built, run from this directory.

~~~sh
lake env python -B verify.py
~~~

When the toolchain, compiled Mathlib and its dependencies are already on the search path, use `python -B verify.py` directly. The script copies the explicit module list to an empty temporary directory, builds the sources and runs [Replay.lean](Replay.lean) in a fresh process. The audit executable is separate from the mathematical imports. Check the [recorded output](audit.txt) for the named declarations and their axiom footprints.

## Start at the two finite statements

* [RankMain.lean](RankMain.lean) gives `Reveal.Ranked.finite_count` and `Reveal.Ranked.controlled_count`. The first uses a menu of weights at each step. The second allows an upper score at the next step and a bound on its time increment. Both use an actual family of distinct sets of a common size. The expression on the left contains the log of the cardinality, the log factorial, and the correction from the starting cap.
* [RankSize.lean](RankSize.lean) defines the data of a choice, its score and its reward. The conditions in the structure are explicit. Passing them does not entail that a particular numerical score has been reached. The last comparison with the global controls is a mathematical step in [the paper](../Ranks.pdf).
* [RankCombine.lean](RankCombine.lean) gives `weighted_reveal`. Its right side is the drop of the expected potential after one further point, for the same cuts. Its left side contains all tested lines and the lower comparison charged for every possible past witness. The condition on a retained pair holds in both orientations.
* [RankFamily.lean](RankFamily.lean) uses exchangeability and the at-most-one-witness property. [RankLocal.lean](RankLocal.lean) and [RankInput.lean](RankInput.lean) prove the clipped comparison for three roles and a line-specific threshold.

The eight initial modules through `Blocked` are reused from the [earlier finite counting argument](../../lean/). They define the set family, conditional laws, exchangeability and a line system where distinct lines share no pair of distinct sites. The 15 modules beginning with `Rank` are the new part. [RankBernstein.lean](RankBernstein.lean) proves an interpolation lemma for the second numerical verifier. [RankFlow.lean](RankFlow.lean) proves the finite telescoping inequality.

The 23 modules supplied 360 local declarations for kernel replay. The log also records 154 skipped unsafe or partial compiler auxiliaries. The kernel audit lists 30 targets. The interval tables, bounds on the sums over directions, passage to the limit, prior geometric inputs and random-row argument require separate verification. No asymptotic exponent in the manuscript is claimed as a Lean theorem.
