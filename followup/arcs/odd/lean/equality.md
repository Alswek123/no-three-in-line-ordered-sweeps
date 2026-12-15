# The equality cases in all odd orders

[Formal statements](TinyClassification.lean) · [Paper](../Odd-secants.pdf) · [Build instructions](README.md) · [中文导读](../zh.md)

Let $F$ be a finite field of odd order $q$. For a set of $q+2$ points of $\mathrm{PG}(2,F)$, each of the following conditions is equivalent to the other two.

1. Exactly $2q-2$ lines meet the set in an odd number of points.
2. Exactly $(q-1)/2$ unordered triples of distinct points in the set are collinear.
3. The set is a whole nonsingular conic with one external point adjoined, or $q=7$ and the set is projectively equivalent to the following nine points.

$$
[0:t:1],\quad [t:0:1],\quad [1:t:0],\qquad t\in\{1,2,4\}.
$$

The three coordinate axes each carry three points in the exceptional example. Deleting one point leaves two intact triples. In particular the two alternatives in condition 3 are disjoint. In the paper the first group is written $[0:1:t]$. Inverting the three parameters permutes the same subgroup.

## What exactly is proved

* **OddSecants.Small.equality_all** states the equivalence of 1 and 3 in full, with the coordinates of the exceptional example written out. **classification** uses abbreviations for the same two cases. **triple_classification** uses those abbreviations for the equivalence of 2 and 3. **exclusive** proves disjointness. **Opt.no_four** says that no line contains four points of a minimizer.
* [OddProjective](OddProjective.lean) defines the point type, its homogeneous representative and incidence by the usual dot product. [EqFull](EqFull.lean) defines a conic as the entire point set given by $X^2=YZ$ in some invertible linear coordinates. [EqExternal](EqExternal.lean) counts lines through the added point that meet the conic in one point. [LargeProjectivity](LargeProjectivity.lean) uses an injective additive homogeneous map on the three-dimensional vector space.
* The equality statements use these projective coordinates. [OddStandard](OddStandard.lean) gives the original line minimum in Mathlib terminology. [TripleLeast](TripleLeast.lean) gives both projective and affine triple minima. The classification here is projective.

## How the proof works

1. A line containing at least three selected points is called rich. If one selected point belongs to all rich lines and all of them are trisecants, its removal leaves a $(q+1)$-arc. [EqArc](EqArc.lean) through [EqFull](EqFull.lean) give the conic argument from tangents. [TinyConic](TinyConic.lean) proves the exterior condition and the converse.
2. For $q\ge11$, [EqCubic](EqCubic.lean) through [EqLarge](EqLarge.lean) exploit the degree estimate of the main proof. A possible quartic case leads to four distinct nodes whose derivative products agree up to sign, excluded by interpolation. With only triple points the denominator has degree at most three and its double points are collinear. [EqClassification](EqClassification.lean) puts the conic and the two tangents in the original plane.
3. In small orders [TinyCost](TinyCost.lean) bounds the possible configurations by assigning costs $4,8,16$ to lines with $3,4,5$ points. [TinyDichotomy](TinyDichotomy.lean) uses the incidence arguments to leave only the arc deletion case or a partition into three triples at order seven.
4. The key local input for this reduction is obtained by placing a point on no rich line at vertical infinity. The set becomes the graph of a function with two points at infinity. [TinyFrequency](TinyFrequency.lean) through [TinyClose](TinyClose.lean) compare products of slope differences. With two such clean points the graph is a permutation. Two simple points on a trisecant then have the third as their midpoint. For simple points on distinct trisecants of slopes $m,n$, the joining slope $s$ satisfies $s^2=mn$. [TinyNineSum](TinyNineSum.lean) uses the zero sum of the permutation graph for the order-nine case.
5. For the exceptional partition, [TinyTranslate](TinyTranslate.lean) and [TinyConcurrent](TinyConcurrent.lean) rule out concurrent supporting lines by first and second moments of translates. [TinyAxes](TinyAxes.lean) moves the supports to the coordinate triangle. [TinyAvoid](TinyAvoid.lean) through [TinyZoom](TinyZoom.lean) force the multiplicative cosets and normalize them. [TinySupports](TinySupports.lean) checks the incidences and the absence of an arc deletion directly.

The argument does not assume a classification table or the output of a finite search. The Python enumerations in the parent directory are supplementary checks.
