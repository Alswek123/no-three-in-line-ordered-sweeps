# Exactly 20 points on the discrete torus of side 27

[Read the proof](TwentySeven.pdf) · [中文导读](zh.md) · [Proof source](TwentySeven.tex) · [Lean audit](lean/audit.txt)

For $G=(\mathbb Z/27\mathbb Z)^2$, take a line to be $w+t(a,b)$ with $t$ running over 27 residues and $\gcd(a,b,27)=1$. **The maximum cardinality of a subset meeting each line in at most two points is 20.** This gives $a(27)=20$ in [OEIS A400437](https://oeis.org/A400437). The version consulted for this note gave a lower bound of 20. No priority claim is made.

The same example attains a second maximum. Among finite sets of integer points with **no determinant of three distinct points divisible by 27**, the maximum is also 20. The signed determinant is twice the signed area. This condition forbids some additional triples, for example $(0,0),(9,0),(0,9)$. Over a composite modulus, determinant divisibility alone does not characterize cyclic collinearity.

## Main ideas

1. Through a fixed point there are four directions modulo three, with nine lifts apiece. Pairs sharing the initial digits can use three or nine of these lifts. Counting their cost and bounding each transversal over the field of three elements forces a maximum of three points per cell modulo three.
2. If there are at least 21 points, there are exactly 21. After a change of coordinates, the three cell sizes in each row are constant. The row totals must be $(9,6,6)$ or $(9,9,3)$.
3. In the first array a fine slope through two members of a full cell must point at missing positions in both other columns. Adding those constraints forces a triple in a direction horizontal modulo three.
4. In the second array a four-point transversal fixes a sum of high digits. Computing a sum over nine strips in two ways gives $T=1+T$ in $\mathbb F_3$. The proof keeps the carry arising when the balanced representative of a digit wraps around.

The argument is independent of a search transcript. The 20 points were found by search. All upper-bound cases are proved mathematically. The formal proof uses kernel reduction for elementary checks and the witness.

## Formal statements

All the named conclusions use the namespace `Cube27`. The common vocabulary, including `Valid`, `Cap` and `Exact`, is inherited from the earlier width-six work. The copied source here is self-contained apart from Mathlib.

| File | Name | Interpretation |
|---|---|---|
| [CubeTotal](lean/CubeTotal.lean) | `upper` | Any finite integer board with no cyclic triple has size at most 20 |
| [CubeExact](lean/CubeExact.lean) | `torus_27` | Exact value with cyclic subgroups |
| [CubeExact](lean/CubeExact.lean) | `projected_27` | Exact value using projections of primitive integer lines |
| [CubeOrbit](lean/CubeOrbit.lean) | `orbit_27` | Exact value with 27-step full orbits and the three-way gcd test |
| [CubeArea](lean/CubeArea.lean) | `area_27` | Exact maximum with the determinant test |

[CubeShape](lean/CubeShape.lean) proves the two cases. [CubeOne](lean/CubeOne.lean) rules out the first. [CubeLow](lean/CubeLow.lean), [CubeCharge](lean/CubeCharge.lean), [CubeMoment](lean/CubeMoment.lean) and [CubeQuad](lean/CubeQuad.lean) supply the identities for the second. [CubeTotal](lean/CubeTotal.lean) compares the two totals. In the PDF the three cells in one slanted strip are called $A,G,O$, and the paper's second carry $J$ is called `Jm` in Lean.

## Reproduction

Use Python 3.10+ for the independent witness check. It reads [the point list](lean/CubeWitness.lean), generates all 972 distinct lines, checks all 1,140 determinants, and checks the [file hashes](SHA256SUMS) when present. It does not attempt the upper bound.

~~~sh
python -B -S check.py
~~~

For the full argument use Lean 4.19.0 with Mathlib v4.19.0, Lake and Python.

~~~sh
cd lean
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

When the matching Mathlib and its dependencies are built and on `LEAN_PATH`, the last Python command can also be run directly. The [verification driver](lean/verify.py) recompiles all 30 modules in a fresh temporary directory. [Replay.lean](lean/Replay.lean) starts from the library imports, rejects any local axiom and submits the local safe declarations to Lean's kernel replay. The [recorded run](lean/audit.txt) checked 835 declarations. It skipped 737 unsafe or partial compiler auxiliaries and checked that the 37 named targets depend only on a subset of `propext`, `Classical.choice` and `Quot.sound`. Kernel replay is a second check by Lean, with no independent referee implied.

## Scope and credit

Research draft, 17 December 2026. Alswek directed the project. OpenAI Codex performed the mathematical derivation, implementation, formalization, checking and exposition. The proof and its connection to the public problem are offered for independent review.

For background see [S. Kurz, Caps in Z_n²](https://arxiv.org/abs/1401.4333) and [J. Fowler, A. Groot, D. Pandya and B. Snapp, The no-three-in-line problem on a torus](https://arxiv.org/abs/1203.6604). The torus result does not settle [Prellberg's planar checkerboard Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9). Taking coordinates modulo 27 can create collinear triples even when no three of the original planar points are collinear.
