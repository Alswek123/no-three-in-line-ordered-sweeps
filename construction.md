# A piecewise affine sweep for no three in line

*Computer-assisted research draft, 13 December 2026. Prepared by OpenAI Codex in a user-directed research session. Uses an unrefereed theorem and has no outside verification.*

## 1. Aim and ingredients

Let $F(n)$ be the largest size of a subset of $\{0,\ldots,n-1\}^2$ with no three distinct points on a common real line. The unscaled certificate gives

$$
\liminf_{n\to\infty}\frac{F(n)}{n}
\ \ge\ \frac{46980007}{30000000}
\ >\ \frac{783}{500}=1.566.
$$

The strict margin on the right gives $F(n)\ge\lceil 1.566n\rceil$ for every sufficiently large $n$. The final rescaling in Section 5 gives the slightly stronger coefficient $1.566001$. No effective starting value is supplied. The proof uses [Theorem 2 of Prellberg, arXiv:2612.12629v1](https://arxiv.org/pdf/2612.12629v1). We take that result as a mathematical input and give the reduction and finite verification separately. The lower bound needs **both** a line-capacity pass and an exhaustive angular pass on the same table. See the accompanying run record for their status.

### Source of the search

The density and the wavefront were initialized from the public [warped square-root input at da6e096](https://github.com/agolkjaoi/no-three-in-line-lean/blob/da6e096827279219443ab771e2ad5797cf796a08/docs/paper/warped-wavefront/input.json). The [accompanying note](https://github.com/agolkjaoi/no-three-in-line-lean/tree/da6e096827279219443ab771e2ad5797cf796a08/docs/paper/warped-wavefront) credits radon_spectrist for the original square-root wavefront and discusses conic_weaver's rescaling. We interpolated the starting arrays, added the square-root terms at nodes and refitted the densities and nodal times at finer resolutions. The final clock is entirely affine on triangles. It can turn locally in either coordinate.

The exploratory computation used ray intersections at sampled slopes, gradients of the earlier chord masses, linearized constraints, and repeated searches for high-risk sites. The density was then reduced and rounded to integers, with the times also rounded. Search is heuristic. Neither its floating-point output nor the sampled slopes enter the certificate except through the integers in `v60.dat`.

## 2. From a square to a discrete sweep

The first integer of `v60.dat` is $k=60$. Next come $k^2$ nonnegative integers $h_{ij}$ with $i$ the first coordinate, and then $(k+1)^2$ integers $t_{ij}$. Use the unit square. On the interior of cell $(i,j)$ of its equal $k$ by $k$ partition put $\rho=h_{ij}/10^5$. Set $\rho=0$ on all cell boundaries and outside the square. Interpolate the clock $\tau$ through the values $t_{ij}$ at the nodes $(i/k,j/k)$, affinely on the two closed triangles cut out by the southwest-to-northeast diagonal of each cell. It is continuous. The input checks give $\rho\le 8$, symmetry in the coordinates, and no constant clock triangle.

Take the four direction charts

$$
e=(1,m),(1,-m),(m,1),(-m,1),\qquad 0\le m\le 1.
$$

The line parameter below is displacement in the major coordinate. Write

$$
f_p(e)=\int_{\mathbb R}\rho(p+ue)\,{\bf1}_{\tau(p+ue)\le\tau(p)}\,du,
\qquad
K(p)=\frac{3}{\pi^2}\sum_{\rm charts}\int_0^1 f_p(e)^2\,dm.
$$

The integrand vanishes outside the square. Write $f^{\rm all}$ for the same chord without any time restriction. We require two strict, uniform inequalities.

* For every primitive integer direction of height $b$ (largest absolute component), divide its vector by $b$ to give $e$ up to overall sign. Require $f^{\rm all}_p(e)/b\le B<2$ on every line.
* Require $K(p)\le C<1$ throughout the square.

Give grid site $(i,j)$ at $p=((i+1/2)/n,(j+1/2)/n)$ the mass $\rho(p)/n$. Drop zero masses and order the rest by increasing $\tau$, breaking ties in any fixed manner. The total mass is $n\int\rho+O_k(1)$ by cell counts. This also accounts for all omitted boundary sites.

On a primitive line the step in $u$ is $b/n$. The total mass is at most $f^{\rm all}/b+O_k(1/n)$ and the mass strictly preceding $p$ is at most $f_p/b+O_k(1/n)$. Indeed, the intersection with each triangle and clock half-plane is an interval, allowing singletons, and all densities are bounded. One may split at every boundary and treat the endpoints separately, including coincident edges. There are uniformly $O_k(1)$ pieces. Including all equal clock values in $f_p$ is an upper estimate for every tie order.

Let $R_v$ count unordered earlier pairs on a line through $v$, weighted by the product of their masses. The pair sum on one line is at most half the square of its earlier mass. There are $O(b)$ primitive directions of height $b$ and only $b\le n$ are needed. The sum of the cross and squared error terms is $O_k(1)$. In each chart apply

$$
\sum_{b\le n}\frac{1}{b^2}\sum_{\substack{0<a<b\\(a,b)=1}}g(a/b)
=\frac{6}{\pi^2}\log n\int_0^1g(m)\,dm+O_k(1).
$$

For $g=f_p^2$ the required bounded variation is uniform. For fixed $u\in[-1,1]$, the point $p+ue(m)$ traces a segment. On this segment the cell and time conditions again give only boundedly many constant pieces. Integrating the variation bound in $u$ bounds the variation of $f_p$, and $0\le f_p\le8$. The summation formula follows by first removing coprimality and using the mesh estimate with error bounded by total variation plus endpoint bounds, then inserting $\sum_{d\mid(a,b)}\mu(d)$ and using $\sum\mu(d)/d^2=6/\pi^2$. Axes and diagonals contribute only $O_k(1)$.

Consequently $R_v\le C\log n+O_k(1)$ uniformly. Take a fixed $\varepsilon>0$ less than $1/4$, $2-B$ and $(1-C)/2$. For all sufficiently large $n$ the line masses are at most $2-\varepsilon$ and $R_v\le(1-2\varepsilon)\log n$. Maximum site mass is at most $8/n$. These are precisely the hypotheses we use from Prellberg. The expected size supplied there is $n\int\rho-o(n)$, so some no-three-in-line set has at least that size.

## 3. Exact mass and line capacity

Run `python capacity.py v60.dat`. The sum of the heights is $563760084$ and $k^2\cdot10^5=360000000$. The ratio gives the unscaled mass in Section 1.

In cell coordinates $[0,k]^2$, consider $by=ax+c$, $|a|\le b$, $\gcd(a,b)=1$. By symmetry this suffices. For $a\ne0$ the full chord integral is continuous piecewise affine in $c$, changing formula only at cell corners. Their intercepts are integers. At integer intercept the crossings in the major coordinate occur at multiples of $1/|a|$, so sampling at the midpoints of this exact subdivision computes the integral. Extreme tangent intercepts give zero. For axes take the largest strip integral. Each chord is divided by $bk$ to account for the primitive height and the conversion to the unit square.

| Height | Upper bound on full load |
| --- | --- |
| 1 | $11987623/6000000$ |
| 2 | $1360777/1000000$ |
| 3 | $35460073/36000000$ |
| 4 | $5169969/8000000$ |
| At least 5 | $95571/62500$ |

The tail uses $\max\rho/5$. All entries are less than 2.

## 4. Continuous enclosures for the clock-restricted chords

The remainder describes `fast.cpp`. The use of a finite subdivision gives a statement for every pivot and an integral over continuously varying slope. Checking the chord only at sampled angles would not suffice.

### 4.1 Pivot triangles and slope intervals

Work on $[0,k]^2$. A pivot triangle is half of a square of side $1/D$ cut by the same diagonal as the clock. On the triangle the pivot coordinates and clock are affine. At its three vertices write them as $(X_i/D,Y_i/D,T_i/D)$. Let $\lambda_i$ be barycentric weights. Reflection of the second coordinate, interchange of the two coordinates, or both reduce the four charts to lines of positive slope $s/N$. The integrals use the original symmetric table after interchange and the reflected table when required. In the reflected case the diagonal is reflected too.

For a bin $j\le s\le j+1$, $1\le j<N$, put $z=s-j$. Store six numbers per bin, indexed by vertex and endpoint. Their interpolation uses weights $\lambda_i(1-z)$ and $\lambda_i z$. The sum in `mov` bounds

$$
R D s \cdot k\cdot 10^5 f_p(e),\qquad R=8.
$$

This scaling is useful because the signed corner terms of rectangles become affine in each variable separately. Units in the following two subsections omit $R$ and the integer height until the final addition. Any function affine in the pivot and separately affine in $s$ is exactly its six-entry interpolation. The positive part of such an interpolation is bounded above by interpolating the positive parts.

A cell whose minimum time is at least the largest pivot time can be omitted for integration. Equality there is supported on a finite union of segments and points, since no clock triangle is constant. For each fixed pivot this affects chord integrals only at finitely many slopes. The same observation applies to dropping an individual triangle and to overlap along shared boundaries. The bounded variation argument of Section 2 still includes exceptional directions.

### 4.2 Cells wholly earlier

When the largest cell time is at most the least pivot time, use the entire cell. Put $X=\sum\lambda_iX_i$ and $Y=\sum\lambda_iY_i$. For a corner $(x,y)$ define

$$
L_{xy}=s(Dx-X)+N(Y-Dy).
$$

The projected chord length times $Ds$ is the signed sum of $(L_{xy})_+$ at its four corners, with signs positive at bottom-right and top-left and negative at the other two. For instance, intersect the horizontal span with the two inequalities on the line's vertical coordinate and subtract the corresponding positive parts.

Combine integer-height-weighted signs at each corner to form $c$. If $c>0$, use the six positive parts as above. If $c<0$, both $0$ and $cL_{xy}$ are upper bounds. Pick one formula for the whole bin by the sign at its center and the pivot centroid. The choice only affects sharpness. The routine `rect` implements these piecewise affine terms by range additions. At a change of formula for a negative coefficient the shared endpoint has two separate values, one per adjacent bin. The corrections to `mov` keep the formula of the bin to its left at that bin's right endpoint.

### 4.3 Partly earlier cells

For quick exclusion, enclose the displacements from all pivots to a cell by an axis-aligned rectangle $[a,b]\times[f,g]$ in units $1/D$. Negate both coordinates if necessary so the horizontal upper endpoint is positive. A necessary condition is $b s\ge fN$ and $a s\le gN$. The conservative limits `j0,j1` follow by integer division and clipping. Isolated contacts at interval endpoints have zero angular measure.

Split each remaining cell into its two clock triangles. Parameterize the line by displacement $(r,rs/N)/D$. The three geometric half-planes and the time inequality each have the form

$$
(a+b s/N)r\le u(p)
$$

with $u$ affine in the pivot. Use one upper bound on $r$ and one on $-r$ whose denominators are strictly positive on the whole bin after changing the coefficient signs for a lower face. The numerator for a bound on $-r$ remains $u$. Any such pair is valid. The implementation chooses small upper bounds at the pivot centroid and bin center.

Each selected bound times $s$ is of the form $uNs/(aN+bs)$. The positive part of the sum of the two bounds encloses the scaled length. If clearing the two positive denominators in the unscaled sum gives a nonpositive numerator at the six corners, the whole bin is empty up to zero length by separate affinity.

At a fixed pivot vertex the second derivative of the scaled bound has sign opposite to $uab$. Use the secant for a convex function and the midpoint tangent for a concave function. For $h=2j+1$ the latter at endpoint $e=j$ or $j+1$ is

$$
\frac{uN(4aNe+b h^2)}{(2aN+b h)^2}.
$$

Multiply each upper value by $R$ and round toward positive infinity. Affinity in the pivot for each fixed slope justifies interpolating these upper lines. Take the positive part of the sum at each of the six entries, then multiply by the nonnegative cell height. If either face is unavailable, or if the six values sum to more than the ones from the whole cell width, use the width bound $Ds$ for the entire bin and triangle. The switch always selects one valid envelope over the full domain.

### 4.4 Restoring the slope factor and integrating

Divide each endpoint by $RDsk10^5$, here meaning the product $R\cdot D\cdot s\cdot k\cdot 10^5$, and round up to a multiple of $10^{-6}$. For one vertex let $A,B$ be these two nonnegative bounds. After division by the variable $s$, the interpolation becomes

$$
A+(B-A)\frac{z(j+1)}{j+z}
=A+(B-A)\left(z+\frac{z(1-z)}{j+z}\right).
$$

The mean of its square over $0\le z\le1$ is at most

$$
\frac{A^2+AB+B^2}{3}+\frac{(B-A)_+ B}{3j}.
$$

Indeed, for $B\le A$ use the linear interpolant. Otherwise the increase of the square is at most $2B(B-A)z(1-z)/j$. The implementation rounds both terms upward in units of $10^{-12}$. Whenever a bin estimate is too large one can instead use $8^2$ for **all three** vertices, since $\rho\le8$ and the projected width is at most one on the unit square. The integer guard for very large scaled entries also selects this whole-bin bound.

For $0\le s\le1$, avoid the division at zero. Throughout a horizontal strip in the major coordinate of width one cell, the line's vertical coordinate stays within $k/N$ of a possible pivot ordinate. Take the maximum potentially earlier height in that range for each major-coordinate interval and add these maxima, dividing by $k10^5$ and rounding up before squaring.

Jensen's inequality for the square in the barycentric weights now bounds the angular integral by the same barycentric combination of the three integrated values. Sum over the four charts before taking the maximum over the vertices.

### 4.5 Exact acceptance and coverage

With the normalization $U=10^6$, the maximum accumulated score $V$ gives

$$
K(p)\le\frac{3}{\pi^2}\frac{V}{NU^2}.
$$

Use $3/\pi^2<303964/10^6$ (already implied by $\pi>3.141592$). Accept only if $303964V<NU^3$. A score saturated at $2^{61}$ necessarily fails this test at $N\le16384$. Such a saturated score is only a rejection marker. A finite successful cover yields the uniform constant $C<1$ needed in Section 2.

The first pass covers $x\le y$ by symmetry. The triangle flag $u=0$ adds the southeast corner to the southwest and northeast corners, while $u=1$ adds the northwest corner. On the diagonal only the latter triangle is needed. Each failed triangle splits into four children by midpoint subdivision. The search ends successfully only if no unresolved parent remains. Timings play no part in acceptance. The unsigned digest is a reproducibility aid and does not enter the proof.

The code uses signed 64-bit integers with 128-bit intermediates, explicit checks at narrowings and a build with signed overflow traps. A trap, an incomplete run or failure to reproduce the logged counters should prompt investigation. `spot.py` is a slower arbitrary-precision implementation for checking selected triangles. It recomputes the supporting planes, evaluates corner contributions directly and uses rational tangent lines. The full covering computation is the C++ run.

## 5. Using the strict margin

The [transcript](angular.txt) ends with 2,298,984 evaluated triangles and 1,954,638 accepted leaves. Taking the largest accepted $V/(NU^2)$ over the six levels and using $\pi>3.141592$ yields

$$
K(p)<\frac{1894961208646607}{1894963256537088}
$$

uniformly for the unscaled table. As an optional last step multiply the **mathematical** density by $c=2000001/2000000$, leaving the clock and ordering unchanged. The chord loads scale by $c$ and the kernel by $c^2$. Thus the full load bound becomes $7991752662541/4000000000000<2$ and the kernel remains below $0.99999992$. The same lifting argument now gives

$$
\liminf_{n\to\infty}\frac{F(n)}n
\ge \frac{31320020326669}{20000000000000}
=1.56600101633345 >1.566001.
$$

Consequently the claimed integer bound is $F(n)\ge\lceil 1.566001n\rceil$ for all sufficiently large $n$. Do not round the scaled individual cells. The factor is applied symbolically after verifying the original table. Run `python margin.py` for the rational calculation, including bounds on $\pi$ from Machin's formula. The script assumes the scores in the transcript. The C++ replay is needed to check them.
