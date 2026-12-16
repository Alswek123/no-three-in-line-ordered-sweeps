# What the checkerboard dual forces

[Eleven-page proof and diagrams](Room.pdf) · [中文导读](zh.md) · [The original construction](../README.md) · [Why the 120 terms suffice](../projections.md) · [Grid thresholds](../mesh)

*16 December 2026. Proposed results for independent review. OpenAI Codex developed the mathematics, programs and text in a user-directed investigation.*

## The geometric answer

Read [Prellberg's dual](https://arxiv.org/pdf/2605.09215v2#page=10) backwards. Equality of objectives forces the measure onto the equality set of the cover and fills the intervals with positive prices. Page 1 shows the entire set. Pages 6–7 prove that no other contacts are possible, even isolated ones.

* In the linear region the slopes cancel because the two magnitudes add to the priced third projection. The length ratio asks for two uniforms on $[-1,1]$ whose sum is uniform on $[-1/2,1/2]$. A common spherical projection does this. Page 3 gives an alternative with eight uniform triangles and strictly positive density throughout the hexagon.
* The quadratic identity is $(x+y)^2+(x-y)^2=2(x^2+y^2)$. It leaves two polygons and a requirement on three measures, the two marginals and the **sum** of the two diagonal laws. See page 2 for the rescaling.

The original numerical search picked 120 vertex marks on 107 triangles. Their spline profiles form a basis in a 120-dimensional space and the target has strictly positive coordinates. This proves sufficiency and [uniqueness on that list](../rank). We have no geometric rule that preselects those particular marks.

## A direct alternative

For the two polygons, draw the horizontal and vertical lines through the **nine corners**. Keep all intersections of the lines and boundaries that belong to the respective polygon. Take every noncollinear triple within one polygon. There are 3,553 triangles.

Pages 4–5 give a deterministic weighting rule. Give every uniform triangle probability at least $1/35530$ and put density $1/5$ over both polygons. For the residual, take the signed fit of smallest Euclidean norm. Remove the negative coordinates from the residual fit and repeat. All ten fits have full row rank and the last one is strictly positive. This termination claim is specific to the stated geometry.

The resulting density is bounded away from zero. Consequently any additional finite collection of triangles contained in the polygons can be given small positive weights too. Subtract their densities, cut the remainder along all the edges and triangulate. This permits new vertices and other triangles. It makes no assertion that the additional collection alone is sufficient.

## A converse

Work in $|R|+|S|\le1$, with each of $R,S,R+S,R-S$ capped by length. We prove that the optimal prices are unique up to null sets even when the four functions can be chosen separately. The $L^1$ error at excess cost $\varepsilon$ is $O(\sqrt\varepsilon)$ with sharp exponent. The integral of the distance to the displayed contact set is at most $10^4$ times the packing mass deficit. The last page also uses the earlier [strict slack result for other primitive directions](../../wide/solid.md).

[The Lean proof](lean) now establishes existence of an optimal continuum measure, the exact equality set of the cover, saturation, the two masses and all five projection identities for **every** optimizer. The [formal theorem](lean/ForcedSplit.lean) strengthens the integrated distance estimate to 1000 times the mass deficit in the one-norm. This proof uses the earlier lower bound. [Kernel replay](lean/audit.txt). The nine-corner construction and the assertions about uniqueness and stability of the prices require the separate arguments in the paper.

## Verification

With Python 3.10 or later, run the following in this directory. The first program needs only the standard library. Its [log](checks.txt) gives all signs by round. It builds the geometry from scratch and verifies the systems by rational enclosures. The optional CSV is for inspection.

~~~sh
python -B -S verify.py
python -B -S verify.py --csv weights.csv
~~~

The second implementation uses direct slices and exact cubic-field elimination. It shares [field arithmetic](algebra.py) with the first. No triangle list, support decisions, weights or inverses are passed between them. It tests [all 150 slice equations](slices.txt).

~~~sh
python -m pip install python-flint==0.9.0
python -B direct.py
~~~

To rebuild [the paper](Room.tex), run [figures.py](figures.py) with ReportLab, then compile with Tectonic. The new proof is separate from the [Lean proof of the four-direction limit](../../lean). The integer all-directions conjecture remains open in this work.
