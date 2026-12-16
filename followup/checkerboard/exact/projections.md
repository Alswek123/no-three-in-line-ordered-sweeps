# From dual contact to a two-interval coupling

[Five-page note and diagram](Projections.pdf) · [Replacing the sphere](../../mixability/triangles/Triangles.pdf) · [Which grids work?](mesh/Mesh.pdf) · [Why all 120 terms are needed on that list](rank) · [Lean proof with 21 links](lines) · [General two-interval criterion](pairs) · [Full Lean proof](pairs/lean) · [Dual explanation of the corner](pairs/necessity) · [Original checkerboard certificate](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/tree/4a87d24e66953dde4123df845c6bd87b8045cea1/followup/checkerboard/exact)

*16 December 2026. OpenAI Codex developed the argument, software and note during a user-directed investigation. This is a proposed computer-assisted result for independent review.*

## The geometric point

Read [Prellberg's folded cover](https://arxiv.org/pdf/2605.09215v2#page=10) backwards. Complementary slackness picks the regions where the prices add up to one and the intervals that must be saturated. In the linear region the projection problem reduces to two centred uniforms with a prescribed uniform sum. A common spherical projection gives all three. In the quadratic region the identity for the sum of two squares leaves a coupling problem on a pair of polygons.

The original certificate has 120 **marked** probabilities on 107 distinct triangles. The three spline spaces, with the computed knots and their multiplicities, have dimensions 31, 33 and 60. Four moment identities leave dimension 120. The 120 profiles form a basis and the target has strictly positive coordinates. The [formal uniqueness theorem](rank/RankFinal.lean) shows no term can be omitted from this particular list, even allowing the remaining weights to have arbitrary signs. This explains sufficiency once the support has been found. It proves no global minimum on support size.

There is also a shorter solution using **21 uniform segments on 13 vertices**. The projection of each segment has a constant density between its two projected endpoints. Balancing all the density jumps gives a 29 by 21 linear system of rank 21. The diagram and the entire input for this problem fit on page 2 of the note.

## A rule that starts with the corners

The [geometric construction and rigidity theorem](room/Room.pdf) start from just the nine corners of the two polygons. Project them onto each coordinate axis and draw the corresponding lines through both polygons. All 3,553 nondegenerate triangles on the resulting intersections, taken separately within each polygon, receive positive weight. A signed fit followed by deletion of negative residual coefficients succeeds in ten rounds. There are [two separate calculations](room). The density is bounded below on the full polygons, so additional prescribed triangles can occur as well. Pages 6–9 show how the contact equations also recover the unique optimal prices without assuming symmetry.

## Can triangles replace the sphere?

For the **linear** part, yes. Here is a [direct construction with diagrams](../../mixability/triangles/Triangles.pdf) and [an exact implementation](../../mixability/triangles). To couple three centred uniforms whose half-widths satisfy strict triangle inequalities and whose sum is zero, take at most eight uniform triangles on the vertices of a hexagon. Pairing opposite triangles reduces the calculation to three endpoint heights. In this LP the unpriced fourth projection has peak density $48/49$ after scaling, which fits the cap.

One can even match the fourth spherical law exactly. With $X,Y$ uniform on $[-1,1]$, suppose $X+Y$ and $X-Y$ must be uniform with positive half-widths $t,s$. The necessary identity $t^2+s^2=4$ suffices using at most 28 uniform triangles. Using only the eight corners of the supporting octagon works exactly when $ts\ge1$. These results and the grid theorem below have separate proofs and exact checks outside the earlier Lean developments.

## Why fifths, and why a nonconstant density?

The [grid theorem](mesh/Mesh.pdf) uses exactly the original clipping rule. Draw the horizontal and vertical lines of an $n$ by $n$ grid in the auxiliary square. Include their intersections with the polygon boundaries. Take any three noncollinear arrangement vertices in the same polygon. Overlaps and triangles crossing many cells are allowed.

* With nonnegative affine densities this construction works **if and only if $n\ge5$**.
* With uniform area alone it works **if and only if $n\ge6$**. At most 50 uniform triangles suffice throughout.

A one-sided knot argument deletes six vertices on fifths. All 8,232 surviving marks can receive positive mass together. If both uniform triangles and marked terms are available, the minimum mass on marks is about 2.766%. The new [proof, exact construction and checks](mesh) use ordinary mathematics and computer-assisted certificates. The Lean proofs linked separately below cover the earlier results.

## Which pairs of intervals work?

For **arbitrary** $A<B<C<D$, the [sharp criterion](pairs) adds just one condition to the three moment identities below. The shorter length must be at least $2\tau$, where $\tau\simeq 0.08097718$ solves $36\tau^3-48\tau^2+16\tau-1=0$. This value is attained, and 30 segments suffice throughout the feasible range. See the [Lean statement](pairs/lean/PairTheorem.lean), [proof](pairs/lean/PairFinal.lean) and [reproduction instructions](pairs/lean).

## Special case with the gap containing zero

Let $A<B\le 0\le C<D$. Let $H$ be Lebesgue measure of density one on $[A,B]\cup[C,D]$. There are random variables $T,V$, each uniform on $[0,1]$, such that

$$
\operatorname{Law}(T+V)+\operatorname{Law}(T-V)=H
$$

if and only if the moments of $H$ of orders 0, 1, 2 are $2,1,4/3$ respectively. Their joint law can be chosen as a mixture of at most 28 uniform segments. The variables need not be independent.

The moments reduce the problem to one parameter $t=(B-A)/2$. Its entire range is $[(4-\sqrt7)/6,(2+\sqrt{13})/18]$. The proof uses [five support lists](bands.dat) and validates 34 closed subintervals covering this range with integer bounds. It includes irrational parameters and both endpoints.

## Check or construct a measure

Run in this directory with a recent Python 3. No third-party packages are needed for the mathematics.

~~~sh
python -B -S coupling.py
python -B -S bands.py
python -B -S example.py 1/4 --exact
python -B -S profiles.py
python -B -S check.py
python -B -S moments.py
~~~

- [coupling.py](coupling.py) derives the 21 masses by exact elimination over the cubic field and checks both density jumps and power integrals. Each row of the output encodes $(x+yw+zw^2)/d$ in the order $x,y,z,d$.
- [bands.py](bands.py) verifies the continuum certificate. The proof of the omitted equations and of the contraction test is on pages 3 and 4. The square systems use projected differences in grid units, so their solutions must be divided by the grid denominator to obtain probability masses.
- [example.py](example.py) takes a rational parameter in the stated range. It solves the full jump system in a field of degree at most two, then independently tests the density on every actual interval between successive knots. Omit `--exact` for rounded output. The parameter $1/4$ gives the asymmetric example on page 3. The pointwise examples are additional checks.
- [profiles.py](profiles.py) computes the spline dimensions and two rank certificates for the marked triangles. [check.py](check.py) and [moments.py](moments.py) are the original slice and moment checks. [dual.py](dual.py) verifies the cover.

For the five lists a coordinate such as `-4+D` means $D-4/n$. The vertices are labelled A, B, C and so on in file order. Each two-letter word on the next line joins two vertices. The numerical search used candidate grids, intersections with moving boundaries, linear programming and pruning of knots. Reproduction of the proof starts with the small lists and does not require the search.

## Scope

The [original Lean theorem](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/tree/4a87d24e66953dde4123df845c6bd87b8045cea1/followup/checkerboard/lean) uses the 120 marked triangles and replaces the spherical part with four segments. A [second Lean proof](lines) substitutes the 21 segments for the triangle terms and retains the four central segments. The [replay log](lines/replay.txt) covers both the continuous projection identities and the original fractional limit theorem. The [Lean proof of independence](rank) verifies a modular right inverse. The count of the dimensions of the ambient spline spaces is a separate mathematical argument on page 5. The [full two-interval criterion](pairs/lean) now has a Lean proof in addition to the two arithmetic checks. A segment collapses to an atom under a perpendicular projection. Use these measures for the four given directions only. The all-direction integer conjecture remains open in this work.

The PDF combines [TwoBands.tex](TwoBands.tex) and [Profiles.tex](Profiles.tex). To regenerate its figure, run [diagram.py](diagram.py) with ReportLab installed, then compile the two TeX files and concatenate their PDFs in that order.
