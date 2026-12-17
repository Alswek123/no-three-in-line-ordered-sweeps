# Projection tests for the counting bounds

These checks concern the inequalities on pages 15–18 of [Ranks.pdf](../Ranks.pdf). The contact table is specific to the sixteen polygons. It is not the full-diamond certificate for an ordered sweep. All checks are independent of the numerical search that proposed the tables.

## Reproduction

Use Python 3.10 or newer and a C++20 compiler supporting signed 128-bit arithmetic. Run in this directory.

~~~sh
python -B -S dualcube.py
python -B -S contact.py
clang++ -O3 -std=c++20 -pthread -ftrapv supports.cpp -o supports
clang++ -O3 -std=c++20 -pthread -ftrapv tiles.cpp -o tiles
./supports contact.dat 3683500 4
./tiles contact.dat 3683500 5
~~~

The final argument of each executable is a positive thread count. The checks here were run with Zig's C++ driver in C++20 mode with signed overflow traps. Different thread counts give the same ordered output. Expected results are in [uncapped.txt](uncapped.txt), [areas.txt](areas.txt), [supports.txt](supports.txt) and [tiles.txt](tiles.txt).

The whole-square lower bound reuses the [uncapped calculation](../../random/energy/README.md). It gives $I_0>2.5820657$. For the contact bound the stated threshold for the two spatial tests is in millionths. The script [contact.py](contact.py) verifies the table hash, rational brackets around the geometric thresholds and the cost by two methods. Its comparison with $K=1.86$ assumes the pointwise threshold, which is checked separately.

## Contact table and exact scaling

The first line gives $J=72$, $k=297$ and the value scale $10^6$. Each following row gives the 298 nonnegative knot values on the absolute offset interval from zero to one. Each row covers an angular interval of length $1/(2J)$. Endpoint conventions in the angular variable do not affect the integral. The signed table is even, including the slope jump at zero.

With folded coordinates $0\le y\le x,\ x+y\le1$ the four charts are $(1-s)x\pm sy,(1-s)y\pm sx$. The average of their table values integrated with a uniform bin and a uniform position in that bin is exactly $P$ on page 17. Work in millionths throughout. In each traversal, subdivision replaces one triangle by its three corners and the midpoint triangle. A triangle is discarded only when a necessary interval test excludes every relevant piece.

### First enclosure

[Supports](supports.cpp) uses an axis mesh and the two diagonals of every cell, with triangles represented at denominator $n$. Here $n$ is an internal denominator, unrelated to board size. The normalizing denominator for the signed knot coordinate is $D=2Jn$. For a single bin, write the function as a base affine span and slope jumps times positive parts. At a vertex the knot argument runs linearly from one rational to another.

Twice the integral of the positive part of a segment from $a$ to $b$ in integer numerator units is either zero, $a+b$, or $\max(a,b)^2/|a-b|$ if they have opposite signs. For a negative jump round upwards before multiplying. Convexity bounds the interior positive part above by its barycentric interpolation. A positive jump uses the set where the centroid is above the knot as a fixed subset of the angular interval. On a prefix of length $v/w$ twice the integral of the signed segment is $(2aw+(b-a)v)v/w^2$. Use the reversed segment for a suffix and round down.

All contributions are aggregated before taking the minimum over the three vertices and dividing by $8JD$. There is no cancellation between unresolved cells. The 177,960 visits ended with 102,272 accepted leaves and the remaining visits either discarded or split.

### Second enclosure

[Tiles](tiles.cpp) works in $u=x+y,v=x-y$ with alternating diagonals. Its bounding rectangles in $u,v$ are used with slightly larger margins. Put $S=2Jr$ for $r$ subintervals in each bin and $D=2nS$. The program sums the two endpoint values scaled by $D$ on each subinterval. Before dividing by $4SD$ it subtracts twice the scaled maximum chord gap at each positive slope jump, rounded upwards. A chord gap of a convex hinge is maximal at the hinge and is bounded by the expression on page 18. Spatial barycentric weights times angular endpoint weights have the correct mean argument, including bilinear terms. Concave jumps allow direct interpolation. The 303,800 visits ended with 178,931 accepted leaves.

### Integer ranges for the recorded data

The largest actual vertex denominators are 32,768 and 20,480. In the first computation $D<5\cdot10^6$ and the scaled knot coordinates are below $1.5\cdot10^9$ in magnitude. Prefix numerators and aggregate scores are signed 128-bit values. In the second $D<7.6\cdot10^8$, and even the doubled scaled endpoint value is below $10^{17}$ using the accepted input ceiling. The gap numerators use signed 128-bit products. Compiling with signed overflow traps provides an additional runtime check. The unsigned 64-bit rolling digests wrap deliberately and are used only for comparing runs.

A pass is an exhaustive rational enclosure under the implementation and geometry just specified. It is not a Lean proof of these numerical comparisons.
