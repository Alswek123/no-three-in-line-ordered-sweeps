# Why none of the 120 marked terms can be omitted

[Formal statement](RankWeights.lean) · [Main theorems](RankFinal.lean) · [Replay](replay.txt) · [Geometry and dimension count](../Projections.pdf#page=5) · [Background](../projections.md)

*16 December 2026. OpenAI Codex developed this proof and the accompanying code under human direction. The results are open for independent review.*

## A statement about a fixed list

The original data describe **120 marked probabilities on 107 distinct geometric triangles**. If the marked vertex has barycentric coordinate $\beta$, the probability density relative to uniform area is $3\beta$. Write $F,G$ for the laws of the two coordinates and $H$ for the **sum** of the laws of their sum and difference. The target is uniform measure on $[0,1]$ for both $F$ and $G$ and unit density on the two prescribed intervals for $H$.

[Board.Rank.Fits](RankWeights.lean) asks for exactly these three identities against every continuous real function. The candidate weights form an arbitrary vector of 120 **real** numbers. In particular, no sign hypothesis is imposed.

* `Board.Rank.full_rank` proves that the 120 by 120 matrix of scaled moment tests is invertible.
* `Board.Rank.unique_weights` proves that a vector fits if and only if it equals the supplied weights.
* `Board.Rank.indispensable` proves existence and strict positivity in **every** fitting representation on this list. A representation on a proper sublist would extend to the whole list by putting zero at each omitted position. This is impossible.

Thus the target is in the relative interior of the simplex spanned by these 120 profiles. This is a retrospective explanation of sufficiency and irredundancy. Other supports can work, including the [21-segment construction](../lines). No geometric rule for selecting the original list in advance is assumed.

## How to reproduce the argument

1. Use moments of orders 0 through 30 for $F$, 1 through 32 for $G$ and 3 through 59 for $H$. The zeroth moments are linked, and $H_1=2F_1$ and $H_2=2F_2+2G_2$. The knot count explaining this particular choice of orders is on [page 5](../Projections.pdf#page=5). That count is a separate argument. Invertibility alone suffices for the uniqueness theorem.
2. Scale the moment of order $j$ by $90^j\binom{j+3}{3}$. The [simplex integral](../../lean/Simplex.lean) gives a complete homogeneous polynomial in the four scaled knots, with the marked knot entered twice. [RankLift](RankLift.lean) identifies the same recurrence in real and modular arithmetic. [RankWeights](RankWeights.lean) connects the tests with the original integral definition and [original proof](../../lean/Mixture.lean) of the required projections.
3. With $t=w-4$ the relation is $t^3+12t^2+24t-18=0$. [RankNorm](RankNorm.lean) proves that real evaluation on the integral basis $1,t,t^2$ is injective. A zero value would have zero norm. Its reduction modulo five forces all three coefficients to be divisible by five. Division and descent finish the argument.
4. [RankSpecialize](RankSpecialize.lean) now transports the determinant to $t=178$ modulo $10007$. The proof checks the cubic, the arithmetic and compatibility with the determinant expansion. A nonzero value there precludes a zero determinant over the reals.
5. [RankCalc](RankCalc.lean) computes the integer residues from the [original atoms](../../lean/Data.lean). [RankInverse](RankInverse.lean) supplies the columns of a proposed right inverse. [RankProduct](RankProduct.lean) combines eight blocks of checks in the kernel. [RankMatrix](RankMatrix.lean) proves that these 14,400 scalar identities imply the matrix product is the identity.

## Run the checks

Use Lean 4.19.0 with Mathlib v4.19.0. Keep the [original Lean directory](../../lean) in its relative location. With the library search path set, run the following here.

~~~sh
python -B -S verify.py
python -B -S inverse.py
python -B -S ../profiles.py
~~~

The first command is the formal check. It can also be run as `lake env python -B -S /absolute/path/to/verify.py` from a built Mathlib checkout. It builds 13 unchanged original modules and 18 new modules in a fresh directory. [RankReview](RankReview.lean) replays local kernel declarations in a new environment with library imports, rejects local axioms and checks the dependencies of five named results. The log lists skipped unsafe or partial compiler auxiliaries. The three main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

The other two commands are optional checks using the Python standard library. They regenerate the inverse from [triangles.txt](../triangles.txt) and compute the numerical value of a modular determinant and a second minor. The Lean proof needs neither Python calculation to be trusted. Different implementations use the same underlying geometric data. This is distinct from independent human review.
