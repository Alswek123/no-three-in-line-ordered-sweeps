# Lean 4.19.0 replay

[Report](audit.txt) · [Main text](../Parity.pdf) · [Driver](verify.py)

Use a local Mathlib v4.19.0 installation on LEAN_PATH, or run here with Lake.

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

The driver builds 12 local modules in a temporary directory. It assembles a base environment from the library dependencies alone and replays the local declarations with Lean's kernel. The checked run has 218 declarations, skipping 61 unsafe or partial compiler auxiliaries. The driver checks each of the 65 named theorems for axioms outside propext, Classical.choice and Quot.sound.

* [SplitClass](SplitClass.lean) proves the parity and tag cases from integer coordinates. [SplitScores](SplitScores.lean) checks the implications of the two recorded maxima, the slack with three height ranges and elementary envelope inequalities. [SplitRound](SplitRound.lean) proves the order and summation implications.
* [SplitFarey](SplitFarey.lean) and [SplitCover](SplitCover.lean) count reduced fractions in interval lists. [SplitCode](SplitCode.lean) and [SplitPairs](SplitPairs.lean) bound the catalogue per site and count forbidden unions including those with a common anchor.
* [SplitShape](SplitShape.lean) supplies a coordinate construction of the encoding given a valid description for each triple. It checks collinearity, decoding at any anchor and the length of the auxiliary word. The choice of descriptions from arbitrary grid triples, including the denominator cutoff, is in the paper.
* [SplitDelete](SplitDelete.lean), [SplitMean](SplitMean.lean) and [SplitKeep](SplitKeep.lean) prove list avoidance, its cost and the existence of a retained set for a finite law satisfying the inclusion hypotheses. In **finite_avoidance**, the interval widths for each source type are those of page 14. The conclusion tests unions of sizes five and six separately.
* [SplitSpace](SplitSpace.lean) specializes to quantitative spacing for a family linear in each sample. Its theorem **finite_spacing** uses any secondary value function of a source triple. For the self test it reads the second fraction directly from the short word.

No assumption-free Lean proof of either asymptotic theorem or of the original conjecture is claimed. In particular these files do not implement the continuous chord integrals, validate the C++ cover, prove the probabilistic sampling result, or take the limit in board size.
