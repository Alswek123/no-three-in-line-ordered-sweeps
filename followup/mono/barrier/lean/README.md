# Finite line and probability inequalities in Lean 4

Use Lean 4.19.0 with Mathlib at v4.19.0. With the dependencies built, run from this directory.

~~~sh
lake env python -B verify.py
~~~

When the toolchain, compiled Mathlib and its dependencies are already on the search path, use `python -B verify.py` directly. The script copies the explicit module list to an empty temporary directory, builds the sources and runs [Replay.lean](Replay.lean) in a fresh process. The audit executable is separate from the mathematical imports. Check the [recorded output](audit.txt) for the named declarations and their axiom footprints.

## What to read

* [DiamondOrder](DiamondOrder.lean) implements the latest-site estimate in a linear order. [DiamondClip](DiamondClip.lean) checks the tangent after clipping. In [DiamondSum](DiamondSum.lean), `clipped_total` works with an arbitrary finite list of lines and test values. Geometric applications require that each triple is counted on only one line. The function `risk` counts an unordered pair as two ordered pairs divided by two.
* [DiamondSpacing](DiamondSpacing.lean) contains the short-support power inequality and the finite residue-group estimate.
* [DiamondDepend](DiamondDepend.lean) defines the finite weighted expectation, variables, product and factorization hypotheses. [DiamondRemove](DiamondRemove.lean) proves the neighbourhood argument. [DiamondTail](DiamondTail.lean) gives the upper exponential and probability bounds. [DiamondEmpty](DiamondEmpty.lean) gives the lower exponential bound with the correction tending to zero as the neighbourhood weight tends to zero. Pair costs exclude the event itself. For model II on page 4 the correct events use the union of successes on the same three levels.
* [DiamondConstants](DiamondConstants.lean) verifies conditional numerical implications with the first cost bounds, using Mathlib's bound on pi. The conclusions assume their inputs, including the mass lower endpoints. The integral values and spatial enclosures are computed by the programs in [geometry](../geometry/README.md).

A clean local run used Lean 4.19.0, nine proof modules and 33 named targets. The kernel checked 136 local declarations. The audit skipped 115 unsafe or partial compiler auxiliaries. Neither the audit program nor any external numerical verifier is an imported proof dependency.

No full asymptotic theorem in the accompanying manuscript is asserted as a checked Lean declaration. Please review the limiting arguments, sampling estimates, dependence hypotheses and spatial normalization separately.
