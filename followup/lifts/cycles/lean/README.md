# Replaying the two exact optima

[Statement in CutGap.lean](CutGap.lean) · [Audit](audit.txt) · [Coordinates in Lean](CutData.lean) · [Paper, page 15](../Cycles.pdf#page=15)

The theorem `CutBoard.exact_gap` proves the size and colour of the 144-site input, the existence and optimality of a 107-site selection, and the existence and optimality of a fractional solution of mass 108 over the reals. The legal-set condition tests all distinct triples by an integer determinant. The LP uses real site weights, both box bounds and capacity two on every collinear subset. The theorem has no hypotheses about the incidence list or about computations in the Python checker.

## Run

With Lean 4.19.0, Mathlib v4.19.0 and its compiled dependencies on LEAN_PATH, run `python -B -S verify.py` here. Alternatively use the supplied Lake configuration.

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

[verify.py](verify.py) compiles all 11 local modules in a new temporary directory. [Replay.lean](Replay.lean) imports only library dependencies into its base environment, replays 289 safe local declarations through the kernel and checks the axioms of 58 named theorems against propext, Classical.choice and Quot.sound. The recorded run skipped 1177 unsafe or partial compiler auxiliaries. The driver rejects missing targets, warnings, errors and panic messages.

## Proof map

* [CutPoints](CutPoints.lean) and [CutSlope](CutSlope.lean) define the determinant and check the explicit witness by separating slopes at each anchor.
* [CutBlocks](CutBlocks.lean), [CutStar](CutStar.lean) and [CutData](CutData.lean) give the block inequalities and concrete data. [CutResult](CutResult.lean) checks the twelve equations and combines their parities to prove the integer upper bound.
* [CutLoad](CutLoad.lean), [CutPack](CutPack.lean) and [CutPrice](CutPrice.lean) certify the weighted line loads. [CutLP](CutLP.lean) handles the LP upper bound. [CutGap](CutGap.lean) assembles the conclusions.

The degree-four and degree-five arguments are in the paper. Neither is a conclusion of this replay.
