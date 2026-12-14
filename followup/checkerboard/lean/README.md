# Lean verification of the continuous four-direction optimum

**14 December 2026.** Formalization and code by OpenAI Codex in a user-directed research session. The proof uses Lean 4.19.0 and Mathlib v4.19.0. [Return to the checkerboard problem](../README.md) · [From this theorem to the finite board](bridge.md) · [中文说明](../wide/zh.md)

## Main theorem

[Board.square_optimum](Full.lean) proves there is a real number $z$ satisfying

$$
 401z^3-1744z^2+2240z-768=0,\qquad
 1.5768233968738<z<1.5768233968739
$$

which is the **attained minimum** of the sum of the four integrals of $A,B,C,D$ over $[-1,1]$. The four real-valued functions are continuous on the real line, nonnegative on that interval and satisfy

$$
 A(u)+B(v)+C((u+v)/2)+D((u-v)/2)\ge1
 \qquad(-1\le u,v\le1).
$$

The definitions are [SquareCover, ValidPrice and toll](Square.lean), and [squareCosts](Full.lean). Centering the unit square by $u=2U-1,\ v=2V-1$ turns the four forms into these coordinates, with all four density caps equal to one. The theorem does not assume symmetry of the prices.

This is the **continuous dual** problem. The [finite duality and grid transfer](bridge.md), [all-slope tests](../wide/README.md) and [integer results](../wide/integer.md) remain outside the Lean theorem. In particular, the full finite LP conjecture is not yet an end-to-end Lean proof.

## Rebuild

[Local verification logs](../verification/README.md) include both clean builds.

Use a Lean installation managed by Elan and Python 3.10 or later. From this folder run

~~~sh
lake update
lake exe cache get
lake env python -B verify.py
lake env python -B verify.py --wide
~~~

The two verification commands also work directly with Lean 4.19.0 on PATH and the corresponding compiled Mathlib and dependencies on LEAN_PATH. This direct route was used in the local tests. Each check builds the project modules in a new temporary directory. The two inputs have separate builds. The default uses [120 triangles](../exact/triangles.txt). The second uses [133 triangles](../wide/wide.txt), replacing the encoded table and the two explicit length assertions only. The table is the only proposed numerical witness in these proofs. No asserted outcome of a numerical LP or an external verifier is imported.

[encode.py](encode.py) clears denominators and changes basis from $w$ to $t=w-4$. Run **python -B encode.py --check** to compare the default witness with [Data.lean](Data.lean). Correctness of the main theorem is independent of trusting the encoding script. Lean verifies the actual list in the proof.

Inspect the final axiom report. The expected dependencies of **Board.square_optimum** are **propext**, **Classical.choice** and **Quot.sound**. All computations in [Finite.lean](Finite.lean) and the extra support check in [Support.lean](Support.lean) use kernel reduction. No native decision tactic or admitted proof is used.

## Proof structure

1. [Cubics](Cubics.lean), [Field](Field.lean), [Reduction](Reduction.lean) and [Aggregation](Aggregation.lean) implement arithmetic for $t^3+12t^2+24t-18=0$ and prove the divided-difference reduction. Exact divisions are checked by multiplying back. [Finite](Finite.lean) evaluates the resulting identities on the supplied list.
2. [Primal](Primal.lean), [Powers](Powers.lean) and [Moments](Moments.lean) prove positivity, nondegeneracy and the identities for **every** natural moment. [Slices](Slices.lean) and [Simplex](Simplex.lean) relate them to actual iterated integrals on the triangles. The barycentric weights are $x,s-x,1-s$ on $0\le x\le s\le1$ with density $6x$.
3. [Uniqueness](Uniqueness.lean) and [Mixture](Mixture.lean) use polynomial approximation on a compact interval to obtain the identities for every continuous test. [Parameters](Parameters.lean) isolates the cubic value of the objective.
4. [Segments](Segments.lean), [Middle](Middle.lean), [Support](Support.lean), [Prices](Prices.lean) and [Lower](Lower.lean) integrate any folded cover against the witness. The result is **Board.checkerboard_continuous_lower**.
5. [Dual](Dual.lean), [Cover](Cover.lean), [Costs](Costs.lean) and [Optimum](Optimum.lean) construct and verify attaining prices by polynomial inequalities and exact integration. This rederives the [Prellberg upper cover](https://arxiv.org/pdf/2605.09215v2#page=10) without invoking the Python subdivision of 31 cells. [Square](Square.lean) and [Full](Full.lean) prove the equivalence with the full four-price minimum by symmetrizing and unfolding.

## Four segments in place of the sphere

In the notation of [the original certificate](../exact/README.md) set $k=(1+p)/2$. In coordinates $(x,1-y)=(k+hU,k+hV)$ put mass $h/4$ uniformly on each of these four parameter segments.

| Start | End |
| --- | --- |
| $(-1,1)$ | $(0,1/2)$ |
| $(-1/2,1)$ | $(0,0)$ |
| $(-1,1)$ | $(-1/2,0)$ |
| $(-1,1/2)$ | $(0,0)$ |

The pooled $x,1-y$ projections supply unit density on $[c,d]$. The projection $x-y$ fills $[e,f]$ with unit density. The projection $x+y$ contributes density $1/3$ on each of $[1-2h,1-h/2]$ and $[1-3h/2,1]$. Both lie above $g$ and their overlap has density $2/3$. This gives a proof using only one-dimensional substitutions for the middle portion. The [all-slope witness](../wide/README.md) uses the original sphere because a segment puts its entire mass on a single line.
