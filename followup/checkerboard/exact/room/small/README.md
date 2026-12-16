# Thirty-one uniform triangles on seventeen points

[Four-page proof](Small.pdf) · [中文说明](zh.md) · [Exact checks](checks.txt) · [Lean proof log](lean/audit.txt) · [Why there are two polygons](../Room.pdf)

*16 December 2026. Proposed proof for independent review. OpenAI Codex developed the mathematics, computations and drafts in a user-directed investigation.*

## A smaller construction

This is a replacement for the **quadratic part** of the [checkerboard LP proof](../../../lean), in the normalization of the [contact theorem](../lean). It addresses the measure, without giving an integer solution to [Prellberg’s second conjecture](https://arxiv.org/pdf/2605.09215v2#page=9).

The original table has 120 vertex marks on 107 geometric triangles. We know how to verify that table and explain its size for its chosen knots. We do not have an a priori geometric recipe for that particular list. Here we use uniform area and 17 points. The first page of the note illustrates why a boundary condition on one diagonal forces an extra point on a particular vertical line.

* There is a solution on 31 triangles with strictly positive weights. Five of these cover both polygons with an area density greater than $1/150$ almost everywhere.
* There is also a solution using all 130 available triangles with probability at least $1/10000$ each.
* Each of the 17 points is necessary in this dictionary. For any feasible representation, the sum of the probabilities of the triangles having a given point as a vertex exceeds $1/180$. The exact minimum for each point is on page 3, with the field elements in [bounds17.txt](bounds17.txt).
* The 17 minima are separate optimizations. Only noncollinear triples from a single polygon are admitted. No minimality is asserted among all choices of coordinates or all classes of densities.

## Reproduce the computations

Use Python 3.10 or newer without optimization. The following command uses the standard library alone.

```sh
python -B -S verify.py
```

[The first check](basis31.py) takes two interior samples on each interval. Its matrix has 60 rows, first the $X$ levels, then $Y$, then the pooled diagonal levels, in increasing order, omitting the gap. Within each interval use its lower trisection point first. The short [deletion witnesses](prices17.txt) use zero-based row indices. Each line is a point label followed by pairs of a row index and its signed integer coefficient.

[The optimization check](minima.py) uses [17 extremal bases](extreme.txt) to recover a nonnegative solution and a linear lower bound at the same value. [The second implementation](jumps.py) starts with the coordinates and uses jumps in the profiles and slopes, with the reciprocal cubic and no imports from the first implementation. It reuses the proposed bases. The two programs agree on all 17 exact values. This is computational cross-checking by the same investigator.

A label like `-127` uses vertices 1, 2 and 7 in the green polygon. A field element in [the area weights](lean/triangles31.txt) or the bounds file is encoded by four integers $i,j,k,d$ for $(i+jw+kw^2)/d$. Each line of the area file gives the weight followed by three coordinate pairs, each scalar in that format. The root $4<w<5$ satisfies $w^3-24w+14=0$.

## Lean scope

With Lean 4.19.0 and built Mathlib v4.19.0 available on `LEAN_PATH`, run the following from this directory.

```sh
python -B -S lean/verify.py
```

The script reads 12 unchanged modules from [the original proof](../../../lean) when absent locally. It compiles 25 modules in a fresh temporary directory. [The replay](lean/AreaReview.lean) starts from the imports, rejects local axioms and checks the six named targets. It skips unsafe and partial compiler auxiliaries. The final dependencies of the six targets are propositional extensionality, classical choice and quotient soundness.

[Mixture.lean](lean/Mixture.lean) uses the constant density 2 on a reference simplex of area $1/2$. Its theorem `Board.continuous_projections` applies to all continuous real test functions. [Moments.lean](lean/Moments.lean) includes the count, positivity, nondegeneracy, total and moments. The coordinates stored in [Data.lean](lean/Data.lean) are multiplied by 180 and use $t=w-4$. The linear part of the LP proof still uses four segments. The 17 sharp minima, rank, all-triangle fits and geometric picture are outside this Lean proof.

[plot.py](plot.py) only draws the figure and uses ReportLab. To typeset the note with the existing figure use `tectonic Small.tex`.
