# Lean proof of the sharp two-interval criterion

[Statement](PairTheorem.lean) · [Final theorem](PairFinal.lean) · [Laws](../necessity/PairedLaw.lean) · [Kernel log](replay.txt) · [Seven-page mathematical note](../Sharp.pdf)

*16 December 2026. OpenAI Codex developed this proof and the supporting programs in a user-directed investigation. The formal statement and its connection with the motivating problem are open for independent review.*

## What is proved

Take real $a<b<c<d$. Can two random variables $X,Y$ with uniform marginals on $[0,1]$ have the **sum of the two laws** of $X+Y$ and $X-Y$ equal to unit density on $[a,b]$ and $[c,d]$, zero elsewhere? Dependence between $X$ and $Y$ is allowed.

[PairTest.two_intervals](PairFinal.lean) proves the following equivalence, a support bound, and attainment of the threshold. The answer is yes precisely when

$$
(b-a)+(d-c)=2,\quad (b^2-a^2)+(d^2-c^2)=2,\quad (b^3-a^3)+(d^3-c^3)=4
$$

and $\min(b-a,d-c)\ge 2\tau$. Here $36\tau^3-48\tau^2+16\tau-1=0$ with $0.08097<\tau<0.08098$. The three equalities are the constraints on moments of orders 0, 1 and 2. For every feasible choice a mixture of at most 30 uniform segments works. Some feasible choice has shorter length exactly $2\tau$. There is no claim that 30 is minimal.

The proposition [Classification](PairTheorem.lean) quantifies over a probability measure on the real plane with coordinate projections. The marginal and pooled laws are expressed by integrals against **every continuous real test function**. The conclusion constructs an actual [measure](PairMeasure.lean), a finite sum of weighted images of Lebesgue measure on $(0,1]$ by affine parametrizations. Zero weights can be discarded. Every positive weight has nonzero projected length in all four directions by [Balanced](PairSticks.lean).

## How the check works

1. [The necessary conditions](../necessity) follow from moments and a positive-part inequality. Reflection reduces sufficiency to $t=(b-a)/2\le 1/2$. [PairRange](PairRange.lean) recovers the four endpoints using $12t(1-t)(\delta^2-1)=1$ and $\delta>0$.
2. The [49 pieces](PairData.lean) provide a closed cover from $0.08097$ to $1/2$ with **301 closed panels**. This extends slightly below the root to simplify the rational bounds. The proof invokes the construction only for $t\ge\tau$. Each panel certifies inequalities for an entire interval, including irrational points. [PairTiles](PairTiles.lean) requires adjacent rational endpoints to match exactly.
3. [PairGrid](PairGrid.lean) decodes integer data for the segment endpoints, projected jumps and approximate inverses. [PairCheck](PairCheck.lean) computes strict row bounds. The integer tests reduce inside Lean's kernel. [PairBand](PairBand.lean), [PairRatio](PairRatio.lean) and [PairValid](PairValid.lean) justify the enclosures and transfer the checks to real inequalities. The supplied approximate inverse is only a hint. [PairSolve](PairSolve.lean) proves existence of positive real weights using a weighted maximum norm and finite-dimensional linear algebra.
4. [PairPatch](PairPatch.lean) handles the corner where the width obstruction is sharp, including a bridge of zero mass at equality. [PairOffsets](PairOffsets.lean) recovers the omitted constraints by moment identities and interpolation. [PairLaws](PairLaws.lean) balances the signed jumps and normalizes the mass. [PairProject](PairProject.lean) integrates the resulting segments.
5. [PairTheorem](PairTheorem.lean) proves the analytic theorem conditional on the finite cover. [PairData](PairData.lean) proves that cover and [PairFinal](PairFinal.lean) closes the theorem with **no remaining cover assumption**.

The [earlier arithmetic checks](../README.md) use the same support lists. Their first implementation uses 300 panels. The Lean encoding uses its own integer bounds and subdivisions. A second computation verifies polynomial identities by substitution. The programs share geometric input. They do not constitute independent human reviews.

## Reproduction

Use Lean 4.19.0 with a built Mathlib v4.19.0. Keep this directory alongside [necessity](../necessity). From here, with the Mathlib search path set, run

~~~sh
python -B -S verify.py
~~~

Alternatively run `lake env python -B -S /absolute/path/to/verify.py` from the Mathlib checkout. The driver needs only the Python standard library. It copies the sources to a fresh temporary directory, builds the modules and runs [PairReview](PairReview.lean) with a fresh environment containing only the external library imports. The replay checks local kernel declarations, rejects local axioms and checks the reported axiom sets. The final target uses only `propext`, `Classical.choice` and `Quot.sound`. As usual the Lean kernel and library setup are trusted. The replay reports any skipped unsafe or partial compiler auxiliaries.

The full check can take well over an hour. The default uses one compiler process at a time. Use `--jobs 2` for concurrent data compilation if memory permits. The replay is serial. The optional `--theory` checks the 26 analytic and checker modules **only**. It omits the finite cover and the unconditional theorem.

To reproduce the data from [pairs.dat](../pairs.dat) in a full checkout, run `python -B -S encode.py`. This extra consistency check is independent of building the proof. No Python arithmetic, external solver, native decision oracle or generated binary is required as a mathematical assumption.

The [checkerboard LP](../../projections.md) motivated this problem. Its [21-segment proof](../../lines) is separate. The present theorem concerns the four specified projections and does not settle the all-direction integer problem.
