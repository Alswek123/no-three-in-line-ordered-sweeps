# Lean proof of BBFT Conjecture 11

[Original problem](https://arxiv.org/pdf/1303.4117#page=6) · [Paper](../Odd-secants.pdf) · [中文导读](../zh.md) · [Build and replay log](replay.txt)

The [paper on consecutive blocks](../bands/Blocks.pdf) determines entire intervals of even arguments near odd multiples of $q$. [Theorem 2 in Lean](../lean/AxisStandard.lean) gives the transition test by even sums. The divisor recurrence and the positive proportion of inputs for prime and prime square orders use separate paper proofs. [Formulas and programs](../bands/README.md) · [Kernel replay](../lean/blocks_replay.txt) · [中文导读](../bands/zh.md).

The [paper on divisibility and conic stability](../inverse/README.md) includes the [next two weights at size $q+2$](../lean/StepThree.lean) for large $q$ and a [divisibility criterion](../lean/DivStandard.lean) for larger even arguments. [Full replay](../lean/divisor_replay.txt) · [中文导读](../inverse/zh.md).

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

This is a second check by the Lean kernel with the imported library as its base. Independent mathematical review and priority assessment remain open. The command above checks the original minimum alone. The [full proof of equality](equality.md) below includes Section 5 and its converse for every odd order.

### Single-file check

[The bundler](single.py) joins the 31 sources in dependency order and keeps just the Mathlib imports. Use a new output filename. The resulting file ends with a statement check and an axiom report.

~~~sh
python -B -S single.py BBFT11.lean
lake env lean -s 65536 BBFT11.lean
~~~

## Full proof including equality in all odd orders

[Classification and proof map](equality.md) · [Formal statements](TinyClassification.lean) · [Single-file replay](equality_replay.txt) · [Modular replay](equality_modules.txt)

[The full driver](verify_equality.py) takes the same setup as the original proof. It joins all 152 local proof sources and builds a fresh single module by default. The optional second command compiles the same sources individually in dependency order. Both execute [KernelEquality](KernelEquality.lean) and check the axiom dependencies of 198 selected statements. The last command only writes the standalone source and requires a new filename.

The modular audit replays seven disjoint groups in order. This avoids a collision of generated private helper names in Lean 4.19.0. Each group may import earlier groups that have already passed replay. Every local module belongs to one group, and the driver requires each target to appear exactly once. The single-file audit needs only library imports as its base. Either audit can keep its fresh output by appending `--out NEW_FOLDER` to the command. The folder must not exist yet.

~~~sh
lake env python -B -S verify_equality.py
lake env python -B -S verify_equality.py --modules
python -B -S single_equality.py EqualityJoined.lean
~~~

The joined replay checks 2,107 declarations from the local proof, skips 251 compiler auxiliaries marked unsafe or partial, and reports the axioms of each selected target. The build from the 152 separate sources checks 2,125 declarations, skips 258 compiler auxiliaries, and returns identical axiom sets for all 198 targets. The SHA-256 of the [bundler](single_equality.py) output is `4481ec105a27277c8c909ef9cdcf9a2b945c721584c53db14579c3b1a2581617` with UTF-8 and LF line endings. The 49 new sources comprise 13 Eq modules for the conic argument and the larger orders, and 36 Tiny modules for the remaining cases, the converse and the final equivalences.

## Extension to larger sets and triples

[Seven-page paper](../larger/Larger-sets.pdf) · [Proof guide](../larger/README.md) · [Full rebuild and replay log](replay_larger.txt) · [中文导读](../larger/zh.md)

The proof of Conjecture 11 can be run on its own. The extension shares its 31 modules and adds 59 modules for larger sets and 13 for triples. Run the following from this directory after the same setup. The single-file route at the end is optional. Supply a fresh file name.

~~~sh
lake env python -B -S verify_larger.py
python -B -S single_larger.py LargerTriples.lean
lake env lean -s 65536 LargerTriples.lean
~~~

[The driver](verify_larger.py) builds the 103 local proof modules from source. [KernelLarger](KernelLarger.lean) replays the declarations with only their library imports in its base environment and tests 94 selected axiom sets. The implementation auxiliaries are treated in the same manner as above. The standalone file generated by [single_larger.py](single_larger.py) imports only Mathlib modules. Its SHA-256 in this revision is `68431f98ddabd820dddafdda117a6f605dafb969334c8b64c79a43bc5bad6fa2`.

### Statements to inspect

* [LargeStandard](LargeStandard.lean) gives **OddSecants.Larger.growing_projective**, **q_plus_three** and **q_plus_four**, with the same line definition and symmetric difference as the main result. The general hypotheses are $1\le a$ and $34a^2+52a+21\le q$ with $q$ odd.
* [LargeMinimum](LargeMinimum.lean) proves **equality** in coordinates. The [model](LargeMapped.lean) takes a projective image to the parabola with its point at infinity, together with $a$ points satisfying [Eligible](LargeEligible.lean). This predicate gives the tangent and noncollinearity conditions.
* [TripleMoments](TripleMoments.lean) defines **triples** as a sum of binomial coefficients over lines. [TripleMinimum](TripleMinimum.lean) gives the doubled lower bound for $a=1$ and in the quadratic range above, and [TripleAffine](TripleAffine.lean) transfers it to the affine plane. [TripleLeast](TripleLeast.lean) includes the matching constructions when $(a-1)2^a<q$, with both minima for $a=1$ in all odd orders. [TripleModels](TripleModels.lean) gives necessary and sufficient conditions for equality under the quadratic range hypothesis.

### Proof map

1. [LargeJets](LargeJets.lean) through [LargeBezout](LargeBezout.lean) bound the number of intersections with multiplicities using polynomial quotients and interpolation at prescribed jets. [LargePolar](LargePolar.lean) and [LargeDual](LargeDual.lean) give the polar estimate and a low-degree equation for the tangent lines. [LargeLift](LargeLift.lean) through [LargeContactBound](LargeContactBound.lean) turn a smooth order-two contact into a direction on this dual equation, giving the contact count in odd characteristic.
2. [LargePad](LargePad.lean) and [LargeAffine](LargeAffine.lean) add auxiliary directions to fit the equal-degree interpolation lemma of the first proof. [LargePair](LargePair.lean) cancels the added factors. [LargeDenSquare](LargeDenSquare.lean) to [LargeFlips](LargeFlips.lean) exclude a square numerator, and [LargeForced](LargeForced.lean) forces degree two. [LargeDualEquation](LargeDualEquation.lean) and [LargeDescend](LargeDescend.lean) obtain a quadratic in the original plane with a nonzero linear part at a selected point.
3. [LargeProjectivity](LargeProjectivity.lean) through [LargeMapped](LargeMapped.lean) convert that equation to the standard parabola. [LargeToggle](LargeToggle.lean) through [LargeTight](LargeTight.lean) count changes of the set of odd secants under insertions and deletions. [LargeNear](LargeNear.lean) combines these estimates with an explicit construction from [LargeSpacing](LargeSpacing.lean).
4. [TripleBound](TripleBound.lean) proves the sharp single-line inequality and the equality test. [TripleGraph](TripleGraph.lean) and [TriplePick](TriplePick.lean) count neighbors by the sum of squares. [TripleGreedy](TripleGreedy.lean), [TripleFamily](TripleFamily.lean) and [TripleRealize](TripleRealize.lean) construct the extra points and verify that they achieve the bound.

## Outline of the proof of Conjecture 11

1. [Degree](OddDegree.lean), [dimension](OddSpace.lean) and [graphs](OddLines.lean) treat affine bivariate polynomials as iterated univariate polynomials. [OddRank](OddRank.lean) and [OddLower](OddLower.lean) bound the loss in dimension as restrictions on successive lines are imposed. [OddMinimal](OddMinimal.lean) and [OddUpper](OddUpper.lean) use minimality and a determinant to prove $e(M-e)\le 2J$.
2. [OddPencil](OddPencil.lean) through [OddCompatible](OddCompatible.lean) construct the tangent and pole functions and prove all the required divisibilities. [OddCount](OddCount.lean) through [OddReduction](OddReduction.lean) turn a violation of the lower bound into a pair of degree at most two. [OddQuadratic](OddQuadratic.lean) through [OddContradiction](OddContradiction.lean) force squares and derive the incompatible signs.
3. [OddDirection](OddDirection.lean) and [OddAffine](OddAffine.lean) work over the rational-function extension $F(u)$ to obtain a direction unavailable in $F$. For an affine point $(x,y)$ the graph is $Y=(y-ux)X+x$. At $X=0$ its value is $x$. At $X=1/(u-m)$ it is $(y-mx)/(u-m)$. These $q+1$ evaluations encode the vertical lines and all finite slopes without collisions between directions.
4. [OddProjective](OddProjective.lean) through [OddProjectiveLower](OddProjectiveLower.lean) handle a general projective set. If every line meets the set, incidence counting suffices. Otherwise a change of coordinates sends an empty line to infinity. [OddParabola](OddParabola.lean) and [OddSharp](OddSharp.lean) give the matching example and the point-set minimum **odd_secants_minimum**.
5. [OddDual](OddDual.lean) proves the equivalence with iterated symmetric difference. [OddSecants](OddSecants.lean) proves **BBFT11** in homogeneous coordinates. [OddEquivalence](OddEquivalence.lean), [OddSubspaces](OddSubspaces.lean) and [OddStandard](OddStandard.lean) transport that minimum to arbitrary three-dimensional spaces using the Mathlib definitions.
