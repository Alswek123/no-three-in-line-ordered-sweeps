# Replaying the row packing lemmas

[Paper · page 47](../Rows.pdf#page=47) · [Audit](audit.txt) · [Nine-site theorem](RowGap.lean) · [Conditional completion theorem](RowBridge.lean)

With Lean 4.19.0, Mathlib v4.19.0 and its compiled dependencies on LEAN_PATH, run `python -B -S verify.py` in this directory. Alternatively use the supplied Lake configuration.

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

The [driver](verify.py) compiles the 13 local modules in order into a fresh temporary directory. [Replay.lean](Replay.lean) starts from library dependencies, replays 187 local kernel declarations and audits 71 named targets. Its allowed axioms are propext, Classical.choice and Quot.sound. It skips 75 unsafe or partial compiler auxiliaries. The driver checks for missing names and diagnostics. See the [saved report](audit.txt).

## Exact conclusions

* [RowDef](RowDef.lean), [RowNine](RowNine.lean) and [RowGap](RowGap.lean) prove `RowPacking.exact_nine` with no external computation hypothesis. It states that the explicit nine-site input is a permutation, lies on a single colour, and has integer optimum 6 and real LP optimum 7. It includes the matching witnesses. The line capacity is defined for collinear subsets using an integer determinant.
* [RowAnchor](RowAnchor.lean), [RowCover](RowCover.lean) and [RowBridge](RowBridge.lean) prove `RowPacking.bridge`. Its premises include the optima on the core, safety of anchors, disjointness from the core, containment, a count and a cover by a finite set of displacements. The conclusions give both shifted optima. This is a conditional theorem. The 720-site hypotheses are checked separately in [Python](../check.py).

## Supporting lemmas

[RowScale](RowScale.lean) proves the exponential lower bound for products of quadratic factors. [RowBudget](RowBudget.lean) supplies a finite nonincreasing choice. [RowHazard](RowHazard.lean) and [RowVariance](RowVariance.lean) cover normalization, survival ratios and weighted second moment calculations. [RowGrid](RowGrid.lean) contains grid arithmetic and affine identities. [RowDecode](RowDecode.lean) covers inequalities for the graph, cycle and parity arguments. [RowRoute](RowRoute.lean) handles the integer flows, margins and residue constraints.

The asymptotic packing proof, algorithmic complexity, full constructions and proof-complexity arguments are in the paper. They are not asserted by the kernel report. The finite enumeration of all small permutations also lies outside this replay.
