# What the kernel replay covers

[Paper](../Large-arcs.pdf) · [Replayed declarations](replay.txt)

These are partial formalizations. There is no Lean proof here starting with a set in the projective plane and ending with a containing conic.

* [ArcContact](ArcContact.lean) checks algebraic identities over a commutative ring and a field. The inputs include coefficients obtained by differentiation. The lemmas cover the affine Hessian, cancellation of the mixed derivative, the two contact equalities, the polar on a branch, the squared determinant relation and the incompatible leading coefficients for a cusp. Actual derivatives and their orders in the geometry are on paper.
* [ArcValuations](ArcValuations.lean) states all local numerical assumptions in the predicates **Local**, **AtRational** and **Away**. The theorem **no_high_degree** uses these assumptions and four global degree identities on a finite index set. It proves $6N\le5p+1$. The separate **threshold** lemma checks the contradictions and the bound used for the conic. Establishing the hypotheses from a normalized curve is the main geometric task in the paper.
* [ArcGridPrice](ArcGridPrice.lean) checks one-period moment arithmetic, two-period prices, long-window cubic evaluations and the numerical combination of several group estimates. The separate [small price table](../../lean/ArcTolls.lean) has its own [replay](../../lean/replay.txt).

With Lean 4.19.0, matching Mathlib and Python 3.10+, run from this directory

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

Given a compiler and Mathlib already on the search paths, run the last command without the two leading words. The verifier builds fresh copies of the three sources and replays their safe declarations in a fresh environment containing library dependencies. It checks each of 26 targets for dependencies on axioms outside the standard three. The audit executable is separate from the proof modules.
