# What is checked in Lean

The project uses Lean 4.19.0 and Mathlib v4.19.0. In this folder, with Lake and Python on PATH, run

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

The recorded [audit](audit.txt) used the matching prebuilt Mathlib tree on the Lean search path. No local project oleans are needed. The driver copies the sources into a clean temporary directory, compiles the modules in order, detects warnings, and reruns local declarations through the Lean kernel in an environment reconstructed from the imports. It prints the axiom dependencies of each target. The record has **27 modules, 396 declarations replayed and 136 named targets**. It skips 84 unsafe or partial compiler auxiliaries.

## Entry points

* [ArcBoard.lean](ArcBoard.lean) proves the reserve completion lemma for the determinant definition on Fin n × Fin n. [ArcInduct.lean](ArcInduct.lean) gives the counting induction.
* [ArcRefine.lean](ArcRefine.lean) bounds each earlier-pair risk as a function of the column coordinate. The files on earlier pairs, column separation, divisors, integrals and meshes are dependencies of this statement. [ArcReflection.lean](ArcReflection.lean) bounds the load on any line defined by a nontrivial integer affine equation.
* [ArcTransfer.lean](ArcTransfer.lean) contains the unconditional theorem `cubic_duo` on the two profiles. It also states `gap_of_transfer` **with** the hypothesis `PaletteTransfer`. The latter requires the preparation stage of the list theorem for these types of profiles. It is a proposition used as a hypothesis, not an added axiom. Its mathematical justification uses pages 9–24 of [the note](../Palettes.pdf).
* [ArcCharge.lean](ArcCharge.lean) and [ArcRefine.lean](ArcRefine.lean) integrate the actual column risk coefficient for the counting estimate.
* [ArcLaw.lean](ArcLaw.lean) checks identities for the sweep. [ArcCompensate.lean](ArcCompensate.lean) proves the conditional drift formula. [ArcProcess.lean](ArcProcess.lean), [ArcTail.lean](ArcTail.lean) and [ArcOutputs.lean](ArcOutputs.lean) give finite adaptive probability inequalities for application to the outer rounds and the counting argument.

## Remaining proof

The kernel has not checked the asymptotic scan law, the full composition of all colours, its estimates on line and pair monitors, or the final counting application. The checks of the probability inequalities use explicit local assumptions. Read the statements together with those hypotheses. The transcript does not establish an unconditional list-colouring theorem by itself.
