# Signed slopes and offsets for two reflected orders

[Application and inequality (1)](README.md#the-geometric-inequality) · [Basic interval rules](../peeling/intervals.md)

Both programs work on the weighted triangles of $g$. The first uses oriented halfspaces, the second uses projected vertices and strips. All geometric estimates use outward integer rounding. The two programs may certify different orders.

## Coordinates

Take pivot cells $[i,i+1]\times[j,j+1]$ divided by $d=2048$ in the centred square, with $-d/2\le j\le i<d/2$. Also keep their coordinate interchanges. Only **interchange** preserves the label. No other symmetry is imposed. A cell with equal indices can be used in full.

Put slope bins $[j,j+1]/N$ for $-N\le j<N$ and offset bins $[u,u+1]/M$ for $-M\le u<M$. Here $j$ is a slope index, independent of the pivot indices. The table records each offset separately. Its reflection has index $-u-1$.

For any fixed row of retained cells merge consecutive columns into intervals. The projection of the resulting rectangles into $X+tY$ for a whole slope bin lies between the corner extrema. Mark **every closed offset bin** meeting this interval. In particular at the lower endpoint $a$ the first possible bin is $\lceil Ma\rceil-1$, clipped at $-M$. At the upper endpoint $b$ the last is $\lfloor Mb\rfloor$, clipped at $M-1$. The marks therefore cover both offsets even at a shared endpoint. They specify the possible integration rows for each signed bin.

## Two independent enclosures

[splitnormal.py](splitnormal.py) starts with all 1,400 triangles from the [expanded list](../../checkerboard/wide/solid.py). It evaluates the sign and case of the centroid and multiplies each original mass by the specified factor. [splitedge.cpp](splitedge.cpp) uses the enclosing box and three outward halfspaces for initial coverage. On each sign $Y=\sigma v$, $v\ge0$, it applies the [edge inequalities](../peeling/intervals.md#edge-halfspaces) directly with signed $j,u$. Those inequalities use only the two ends of the offset bin, the sign of $Y$ and the two ends of the slope bin, so do not require $t$ or $z$ to be positive. The coverage of rows is computed by bit sets.

[splitvertex.py](splitvertex.py) works with the original 175 terms and their eight explicit images. It checks in the basic sector that the first centroid coordinate exceeds the absolute second coordinate. Hence the sign of the sum on an image equals the sign applied to its first coordinate before interchange. In the first case of the weight rule it suffices to check the second coordinates of the vertices in this sector. Indeed, the first coordinate dominates their absolute second coordinate on the sector, as in the [support check](../angular.md#3-pivot-cover). For all remaining triangles the second centroid coordinate is checked positive. The two data files come from separate calculations in the same cubic field.

[splittri.cpp](splittri.cpp) applies the [three-polygon screen](../angular.md#3-pivot-cover) to absolute coordinates after sorting. The screen is used solely for the initial support. Its projections use the [triangle strips](../peeling/intervals.md#triangle-strips) with $t_0=(2j+1)/(2N)$, including negative $t_0$. The bound for the error of a projected vertex uses $|t_0|\le1$. For both signs of $u$, every affine bound uses the endpoint of the offset bin dictated by the sign of the coefficient. The clipped strip extrema include all three edges. The integration rows are computed by differences of interval unions.

The fixed point scales for triangle vertices, coefficients, parameter lengths and the final rounding of the integrals are unchanged from the [basic rules](../peeling/intervals.md). Each projection bound has denominator $P$, with $P=2^{17}$ for the halfspaces and $P=2^{18}$ for the strips.

## Coupled query

At one signed offset bin let $a,b$ be the two nonnegative integer projection bounds from that bin and its reflection, respectively. The score used at that bin is
$$
       \left\lceil\frac{199a^2+(a+b)^2}{200}\right\rceil
       =a^2+\left\lceil\frac{(2a+b)b}{200}\right\rceil .
$$
Thus the maximization uses the **same bin pair** for the two labels. This is an upper bound for $P^2 C(F_U(t,z),F_U(t,-z))$.

For each pivot and slope bin find bounds for both $X+tY$ and $Y+tX$. At the query stage it suffices to use the bin of the floor at the lower and upper endpoints, capped at $M-1$. The halfspace code takes the maximum over all intervening bins. The strip code begins at the same lower index and uses at least as many bins, truncated at the table end. Indeed the coordinate width of a pivot is $1/d$ and $|Y|\le1/2$, so a sufficient number of bins is
$$
   \left\lceil\frac{M(N+\max(j+1,-j))}{Nd}\right\rceil
             +\left\lceil\frac M{2N}\right\rceil+1 .
$$
The maxima over these windows are computed by a monotone queue.

Sum the maxima over both charts and all $2N$ bins to obtain $V$. Since the slope bin length is $1/N$, the geometric integral is at most $V/(NP^2)$. Remove exactly those cells with $608V<1000NP^2$. The final comparison uses signed 128-bit integers. Both checks use signed overflow traps. Unsigned wraparound occurs only in diagnostic hashes.

## Records

| Method | $N$ | $M$ | Initial cells | Rounds | Visits | Remaining |
|---|---:|---:|---:|---:|---:|---:|
| [Halfspaces](halfspaces.txt) | 10,240 | 16,384 | 487,278 | 92 | 20,260,427 | 0 |
| [Triangle strips](triangles.txt) | 12,288 | 16,384 | 739,674 | 94 | 30,333,902 | 0 |

From the repository root use Python 3.10+ and C++20 supporting signed 128-bit integers. Full replays can take several hours.

~~~sh
p=followup/mono/layers2
python -B -S followup/checkerboard/wide/solid.py
python -B -S "$p/verify.py"
clang++ -std=c++20 -O3 -ftrapv -pthread "$p/splitedge.cpp" -o splitedge
clang++ -std=c++20 -O3 -ftrapv -pthread "$p/splittri.cpp" -o splittri
python -B -S "$p/verify.py" --halfspaces ./splitedge --triangles ./splittri --threads 8
~~~

Without executables the [driver](verify.py) rebuilds both data files, checks the arithmetic of the constants and validates the record summaries. When an executable is supplied its entire computation is rerun and matched against the record, including the diagnostic fingerprints. Timing and floating-point diagnostic ratios are ignored.
