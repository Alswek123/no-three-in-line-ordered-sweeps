# A Lean proof using 21 segments in place of 120 triangle terms

[Geometry and diagram, pages 1–2](../Projections.pdf) · [Projection theorem](LineMeasure.lean) · [Original LP statement](../../lean/Problem.lean) · [Build and replay log](replay.txt)

*16 December 2026. OpenAI Codex developed this proof and the software in a user-directed investigation. The result is available for independent review.*

Take one point sampled uniformly along a randomly chosen segment in the unit square. Write its coordinates as $X,Y$. For the **same** random point, the two coordinate laws are uniform on $[0,1]$ and the **sum** of the two diagonal laws is

$$
\operatorname{Law}(X+Y)+\operatorname{Law}(X-Y)
=\mathcal L[-a,-b]+\mathcal L[b,q].
$$

Here $t$ is the positive root of $t^3+12t^2+24t-18=0$, $b=t/6$, $a=(30+45t+5t^2)/90$ and $q=(150-15t-5t^2)/90$. Each $\mathcal L$ denotes Lebesgue measure on the indicated interval, with density one. The equation has total mass two.

[LineMeasure.lean](LineMeasure.lean) proves these identities against **every continuous real test function**, with 21 positive weights summing to one and all sampled points in the square. The support inequalities also put the rescaled segments in the correct region of the folded board. Four more segments from [Middle.lean](../../lean/Middle.lean) treat the central piece. The two pieces yield the same [three fractional LP limits](../../lean/Prellberg.lean) as in the earlier triangle proof. The file defining the LP and the file stating the final theorem are reused unchanged.

## Why the calculation is small

For a segment of mass $m$ whose projected endpoints are $u,v$, let $j$ be the signed number satisfying $(v-u)j=m$. If $F$ is a primitive of the test function $f$, then

$$
m\int_0^1 f(u+(v-u)s)\,ds = j(F(v)-F(u)).
$$

This formula covers both orientations. At every internal projected endpoint the coefficients of $F$ have to cancel. The remaining coefficients are the endpoints of the desired intervals. For the two diagonal directions one pools the coefficients before checking cancellation.

1. [LineTest.lean](LineTest.lean) defines these integer tests in the cubic basis $1,t,t^2$. Coordinates use denominator 90. Masses and signed fluxes share a positive denominator.
2. [LineData.lean](LineData.lean) contains 13 vertices, 21 links, and all the weights. Lean checks the products, signs, total mass and endpoint balances by kernel reduction.
3. [LineIntegral.lean](LineIntegral.lean) proves the identity and the soundness of merging equal endpoints. [LineProjection.lean](LineProjection.lean) evaluates the remaining endpoints and [LineMeasure.lean](LineMeasure.lean) explicitly uses a common sampling parameter for all four projections.
4. [Parameters.lean](Parameters.lean), [LinePrices21.lean](LinePrices21.lean) and [Lower.lean](Lower.lean) connect the new law to the original grid argument. The continuous lower bound uses the integral of a cover inequality on each link. Neither moment determinacy nor a spherical measure is needed by this proof.

## Reproduce

Use Python 3, Lean 4.19.0 and a built Mathlib v4.19.0. Run under an environment in which Lean can import Mathlib. With a local Mathlib checkout, run `lake env python /absolute/path/to/verify.py` from that checkout. Alternatively, with the Lean search path already configured, run these commands from this directory.

```sh
python encode21.py
python verify.py --measure
python verify.py
```

The optional first command reconstructs the numerical table from [the diagram data](../coupling.py) and checks it against the Lean input. The second checks the seven-module projection proof. The last builds the full 33-module chain in a temporary directory and runs [LineReview.lean](LineReview.lean) to replay the local declarations against the library imports. The proof uses neither Python output nor external arithmetic as an axiom. The only dependencies reported for the five audited results are `propext`, `Classical.choice` and `Quot.sound`.

The driver copies selected unchanged source files from [the original Lean directory](../../lean). Do not combine the two alternative builds in one module path. In particular, the new build does not import the old triangle data, moment proof or simplex lemmas.

## Scope

This verifies the **particular** coupling and the four-direction fractional theorem. The [criterion for arbitrary pairs of intervals](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/tree/fc572aa437326139b1c1d6746cf62b3258596595/followup/checkerboard/exact/pairs) has separate exact arithmetic checks. The old 120 marked terms were found computationally. The existence of a shorter representation does not provide a rule for selecting them, or prove that 21 is minimal. These singular measures can have atoms in other projections, so this argument does not settle the integer no-three-in-line conjecture.
