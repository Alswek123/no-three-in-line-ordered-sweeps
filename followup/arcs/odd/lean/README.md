# Lean proof of BBFT Conjecture 11

[Original problem](https://arxiv.org/pdf/1303.4117#page=6) · [Paper](../Odd-secants.pdf) · [中文导读](../zh.md) · [Build and replay log](replay.txt)

The shortest way to audit the meaning is to read [OddStandard.lean](OddStandard.lean). The type of **OddSecants.BBFT11_projective** uses only Lean and Mathlib definitions. It asserts an actual least element, so the conclusion includes an example and a universal lower bound.

* $F$ is any finite field of odd order $q$. The vector space $V$ over $F$ has dimension three.
* A point is a member of Mathlib's `Projectivization F V`. A line is the full set of points whose one-dimensional subspaces lie in a two-dimensional subspace $H$.
* $R$ is a finite set of such point sets. Its cardinality is $q+2$, so the lines are distinct. The expression `R.fold (· ∆ ·) ∅ id` forms their iterated symmetric difference.
* The least attainable cardinality is $2q-2$. This is [equation (1) and Conjecture 11](https://arxiv.org/pdf/1303.4117) of Balister, Bollobás, Füredi and Thompson.

## Reproduce

Use Lean 4.19.0, the matching release of Mathlib and Python 3.10 or later. Run the following commands in this directory.

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

With the compiler and matching Mathlib already on the search paths, only `python -B -S verify.py` is needed. The proof can also be built with `lake build OddStandard`. [The verifier](verify.py) copies the sources to a temporary directory and compiles each with the ordinary Lean compiler. It rejects errors, warnings, panics and unexpected stderr. [KernelReview.lean](KernelReview.lean) is an audit program separate from the proof. It loads the library dependencies, replays the local safe declarations using `Lean.Environment.replay` and checks the axiom dependencies of the listed targets. The allowed set consists of `propext`, `Classical.choice` and `Quot.sound`. The compiler also generates implementation auxiliaries marked unsafe or partial. Lean's replay omits these and the log records their count.

This is a second check by the Lean kernel with the imported library as its base. Independent mathematical review and priority assessment remain open. The optional classification of equality cases in Section 5 of the paper lies outside this formalization. The paper gives a proof of the classification without computer search.

### Single-file check

[The bundler](single.py) joins the 31 sources in dependency order and keeps just the Mathlib imports. Use a new output filename. The resulting file ends with a statement check and an axiom report.

~~~sh
python -B -S single.py BBFT11.lean
lake env lean -s 65536 BBFT11.lean
~~~

## Outline

1. [Degree](OddDegree.lean), [dimension](OddSpace.lean) and [graphs](OddLines.lean) treat affine bivariate polynomials as iterated univariate polynomials. [OddRank](OddRank.lean) and [OddLower](OddLower.lean) bound the loss in dimension as restrictions on successive lines are imposed. [OddMinimal](OddMinimal.lean) and [OddUpper](OddUpper.lean) use minimality and a determinant to prove $e(M-e)\le 2J$.
2. [OddPencil](OddPencil.lean) through [OddCompatible](OddCompatible.lean) construct the tangent and pole functions and prove all the required divisibilities. [OddCount](OddCount.lean) through [OddReduction](OddReduction.lean) turn a violation of the lower bound into a pair of degree at most two. [OddQuadratic](OddQuadratic.lean) through [OddContradiction](OddContradiction.lean) force squares and derive the incompatible signs.
3. [OddDirection](OddDirection.lean) and [OddAffine](OddAffine.lean) work over the rational-function extension $F(u)$ to obtain a direction unavailable in $F$. For an affine point $(x,y)$ the graph is $Y=(y-ux)X+x$. At $X=0$ its value is $x$. At $X=1/(u-m)$ it is $(y-mx)/(u-m)$. These $q+1$ evaluations encode the vertical lines and all finite slopes without collisions between directions.
4. [OddProjective](OddProjective.lean) through [OddProjectiveLower](OddProjectiveLower.lean) handle a general projective set. If every line meets the set, incidence counting suffices. Otherwise a change of coordinates sends an empty line to infinity. [OddParabola](OddParabola.lean) and [OddSharp](OddSharp.lean) give the matching example and the point-set minimum **odd_secants_minimum**.
5. [OddDual](OddDual.lean) proves the equivalence with iterated symmetric difference. [OddSecants](OddSecants.lean) proves **BBFT11** in homogeneous coordinates. [OddEquivalence](OddEquivalence.lean), [OddSubspaces](OddSubspaces.lean) and [OddStandard](OddStandard.lean) transport that minimum to arbitrary three-dimensional spaces using the Mathlib definitions.
