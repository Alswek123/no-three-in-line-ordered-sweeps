# Certifying reverse elimination

[Statement and application](README.md) · [First implementation](peel.cpp) · [Second implementation](edgepeel.cpp)

Here are the enclosure rules for the two successful runs. Each is an upper bound on a continuum of positions. All slope and position bins may include both endpoints. Values on the boundary of a triangle can only decrease the density convention of the proof.

## Common geometry

Use $d=1024$ and pivot squares $[x,x+1]\times[y,y+1]$ divided by $d$ in $0\le Y\le X\le1/2$. Take $0\le y\le x<d/2$ and the eight images under signed coordinate permutations. When $x=y$, the entire square may be used. Index reflections of cells use $i\mapsto-i-1$. A retained cell means its entire closed square remains possible, even when another square containing the same boundary point was removed.

Split $0\le t\le1$ into $N=6000$ bins and $0\le z\le1$ into $M=8192$ bins. Only slope bins in $J$ are needed. The endpoints align, giving 4,590 bins. For a fixed slope bin $j$ and offset bin $u$, compute a single upper bound on
$$
 \int f(z-tv,v)\mathbf 1_A(z-tv,v)\,dv
$$
throughout the two bins. Reflections supply negative offsets. Work with the 1,400 original affine summands, including repetitions. Each triangle $T$ of mass $w$ and twice-area $\Delta$ contributes $6w\beta/\Delta$ on its interior, for the marked barycentric coordinate $\beta$.

For a fixed row of $A$ merge adjacent occupied columns. The projection of a whole run into offsets is enclosed by the extreme values of $X+tY$ over the run and the slope bin. These occur at corners, since the expression is separately affine. Mark every intervening offset bin by that row. At a shared offset endpoint it suffices to take the bin indexed by $\lfloor Mz\rfloor$ capped at $M-1$ throughout, including when querying an interval. The union of marked rows at $u$ contains all possible integration parameters $v$ for that bin. The first implementation tracks changes of unions of integer intervals between adjacent rows. The second uses bit sets, independently for $v\ge0$ and $v\le0$. Boundaries of these row intervals have zero length.

Both input generators use the cubic field of the [density construction](../../checkerboard/wide/solid.md). For a linear expression $aX+bY+c$ the two slopes in the file have error at most one unit last place. The intercept has been rounded with error at most one unit and then raised by two units. This majorizes the expression because $|X|+|Y|\le1$. For a constraint $aX+bY\le c$ the same rounding of the right side relaxes it. The Python programs check the input precision. Both use density scale $B=2^{16}$.

## Triangle strips

[atominfo.py](atominfo.py) uses [the octant support checks](../layers.py) to enclose the original 175 triangles in three polygons before reflections. A square may be skipped if it cannot meet the corresponding support conditions of [the earlier angular computation](../angular.md#3-pivot-cover). These tests apply only to initial coverage or a subdivision. The recorded run did not need further subdivision.

Let $S=2^{23}$. Approximate each vertex coordinate with error at most $1/S$ and denote the integer numerators by $x_i,y_i$. Put $t_0=(j+1/2)/N$ and use projected vertices
$$
 r_i=x_i+\lfloor t_0y_i\rfloor,\qquad
 e=4+\left\lceil\frac{1+\max_i|y_i|}{2N}\right\rceil .
$$
Throughout the slope bin $r_i$ differs from the true scaled projection by at most $e$, allowing for both coordinate errors, the floor, and slope variation. By barycentric interpolation, a point projecting into bin $u$ has a corresponding point in the triangle with vertices $(r_i,y_i)$ lying in
$$
             uS/M-e \le r \le (u+1)S/M+e .
$$
Its true scaled second coordinate differs by at most one.

For the lowest second coordinate of the clipped triangle, start at a vertex with smallest second coordinate. If its first coordinate lies in the strip, this is the answer. Otherwise intersect **all three edges** with the nearer vertical boundary of the strip and minimize over the intersections. Indeed any feasible point can be joined to the starting vertex, meeting that boundary with no increase in second coordinate. Round each interpolation toward the lower endpoint. A vertical coincident edge can use its lower endpoint. Reverse the inequalities for the maximum. Enlarge the resulting interval outwards by one unit at each end. The third edge is necessary. An exploratory implementation using only the two incident edges underestimated some lengths and was discarded before generating the records here.

Write $a,b,c$ for the input density coefficients, still scaled by $B$. Over the triangle use the affine upper bound in $v$
$$
 c+1+
 \left\lceil\frac{|a|(1+\max_i|y_i|)}{2NS}\right\rceil+
 \left\lceil\frac{a(u+\mathbf1_{a>0})}{M}\right\rceil+
 (b-\lfloor at_0\rfloor)v.
$$
The extra unit allows for rounding the slope of this expression even for negative $v$. The other two ceilings account for the angular and offset bins.

## Edge halfspaces

[edgeatoms.py](edgeatoms.py) instead uses the expanded triangle list. For each oriented edge write $aX+bY\le c$ with the interior on the indicated side and $\max(|a|,|b|)=1$. Round outwards as above at scale $2^{23}$. A candidate initial square must meet the enclosing coordinate box and each relaxed halfplane separately. Testing the minimum of a linear form on a square is enough to discard a square when the minimum exceeds the bound. This initial test is independent of the polygon screen.

On one sign write $Y=\sigma v$, $v\ge0$, $\sigma\in\{-1,1\}$. To enclose the projection of a triangle first use its rounded vertex projections at both ends of the slope bin, with two extra coordinate units outwards. For each candidate offset bin, substitute $X=z-\sigma tv$. Each relaxed edge gives the necessary condition
$$
 \sigma\left(b-a\frac{j+\mathbf1_{\sigma a>0}}{N}\right)v
 \le c-a\frac{u+\mathbf1_{a<0}}{M}.
$$
Use the three inequalities to bound $v$ in $[0,1/2]$ at scale $2^{20}$, rounding the lower endpoints down and the upper endpoints up. A zero coefficient with negative right side excludes the whole interval. The density upper bound uses the opposite endpoints. For the scaled density coefficients $a,b,c$ this gives
$$
 c+\left\lceil a\frac{u+\mathbf1_{a>0}}{M}\right\rceil+
 \left\lceil\sigma\left(b-a\frac{j+\mathbf1_{\sigma a<0}}{N}\right)\right\rceil v .
$$
Here rounding the last coefficient upward is safe since $v\ge0$.

## Integration and angular summation

Intersect the bounded parameter interval with the union of marked rows. On each resulting interval, use its length times the mean of the two endpoint upper bounds, rounded up and clipped below at zero. This majorizes the integral even where the affine expression becomes negative off the triangle, since its positive part is convex. Sum over all atoms. Round the resulting projection upward to scale $P=2^{18}$ in the triangle program and $2^{17}$ in the edge program.

For each pivot square and slope bin, enclose all four offsets by their corner extrema and fold by absolute value. The edge program takes the maximum over the resulting bin indices. The triangle program takes the maximum starting at the same lower index over a possibly longer window, truncated at the end of the table. The offset width is at most $(1+j/N)/d+1/(2N)$, even before folding. Thus
$$
 \left\lceil M(N+j)/(Nd)\right\rceil+\left\lceil M/(2N)\right\rceil+1
$$
entries suffice. The window maxima are evaluated by a monotone queue.

For each square sum the squares of the four integer bounds over the chosen slope bins to give $V$. Then $H_A\le V/(NP^2)$. Remove a square only when $608V<3000NP^2$. Both programs use signed overflow traps, a 128-bit final comparison, and unsigned wraparound only for diagnostic fingerprints. Each round reports the number tested, number left, maximum accepted score, minimum tested score and a fingerprint. The [driver](verify.py) checks the count chain and final maximum. With the two executables it recomputes every row of both records.
