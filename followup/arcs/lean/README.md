# Kernel check of the long-window theorem

This is a self-contained Lean 4.19.0 and Mathlib project. [ArcProblem.lean](ArcProblem.lean) is the statement file. It imports no proof files. [ArcMain.lean](ArcMain.lean) proves **ArcLift.eight_fifths**.

For each prime $p\ge7$, for each $n\ge6p$ and every set of distinct sites in the $n$ by $n$ board, if the integer determinants on triples of sites are nonzero and the determinants on triples of **distinct residues** are nonzero in $\mathbb F_p$, then $5|S|<8n$. Forming a finite image in the second hypothesis discards repetitions. This statement permits repeated lifts, both colours and any number of occupied residue rows and columns.

The stronger [ArcLift.long_window](ArcWindow.lean) uses only the four integer line capacities and the modular arc condition. The proof of this part is independent of the $q\le5$ computation, the many-period refinement, Voloch's large-arc theorem, the checkerboard formalization and all numerical tables.

## Reproduce

With Lean 4.19.0, a matching Mathlib installation and Python 3.10 or later, from this directory run

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

With a prepared matching compiler and library on the search paths one can instead run the last command without the two leading words. The script builds all 19 modules afresh in an initially empty temporary folder. [KernelReview.lean](KernelReview.lean) collects safe proof declarations, rejects local safe axioms and replays the declarations in a fresh library environment with Lean's kernel. It also checks the type of the final theorem and the axiom dependencies of the 23 results in [the log](replay.txt). A second pass in the same kernel tests the build and dependency chain. Mathematical interpretation and external review remain separate.

## Repeated diagonal extension

Three additional modules, [ArcTolls](ArcTolls.lean), [ArcDoubles](ArcDoubles.lean) and [ArcShortCounts](ArcShortCounts.lean), verify the finite tables, two moment inequalities and numerical implications used in the [short-window paper proof](../repeated/README.md). These lemmas are separate from the eight-fifths theorem. The geometric partner and saturation counts in the new note are not formalized. The replay checks that each target uses only a subset of the standard three axioms.

## Proof structure

* [ArcDescent](ArcDescent.lean), [ArcProducts](ArcProducts.lean), [ArcTangents](ArcTangents.lean) prove the tangent bound by polynomial divided differences. For an explanation see [the graph proof](../graph.md).
* [ArcNumeric](ArcNumeric.lean) proves the charge and endpoint inequalities. [ArcSpacing](ArcSpacing.lean) proves the discrete cubic lower bound on a second moment.
* [ArcGroups](ArcGroups.lean) and [ArcAccounts](ArcAccounts.lean) combine the two diagonal families, including the correction for isolated heavy residues.
* [ArcLevels](ArcLevels.lean), [ArcAxes](ArcAxes.lean) and [ArcBoard](ArcBoard.lean) work with integer levels and finite subsets of natural-number pairs. [ArcLong](ArcLong.lean) proves the case of two injective axes.
* [ArcAffine](ArcAffine.lean) and [ArcColumn](ArcColumn.lean) move a chosen secant to infinity and prove the bound for the number of occupied columns. [ArcWindow](ArcWindow.lean) treats all arcs, and [ArcMain](ArcMain.lean) returns to the two raw determinant hypotheses.
