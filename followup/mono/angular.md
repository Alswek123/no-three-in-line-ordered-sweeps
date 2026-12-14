# A finite certificate for the two angular integrals

This accompanies [the packing result](directions.md). The two strict bounds concern all real pivot positions in the support and the full indicated angular intervals. They are established by interval arithmetic and subdivision.

## Reproduction

From the repository root use Python 3.10 or later and a C++20 compiler with signed 128-bit integers and signed overflow traps. The full run uses roughly 1.3 GB of working memory.

~~~sh
python -B -S followup/checkerboard/wide/solid.py
python -B -S followup/mono/layers.py
clang++ -std=c++20 -O3 -ftrapv -pthread followup/mono/radon.cpp -o radon
python -B -S followup/mono/layers.py --exe ./radon --threads 8
~~~

The first command confirms the underlying measure, projection bounds and normalization. The second checks the 19 input hashes and the arithmetic of the stored tree summaries. Only the last recomputes every maximum and compares every record, including a diagnostic digest of the cells and their two scores. The local second compilation removed native CPU tuning and used regenerated inputs. This tests reproducibility with shared code. A digest alone would not prove coverage.

## 1. Prefix densities

Work with the [1,400 marked triangles](../checkerboard/wide/solid.md). The original 175 pieces can each be put in a sector $x\ge |y|$ after taking $x=(1-a+b)/2,y=(1-a-b)/2$ for coordinates $(a,b)$ from the construction. The eight symmetries use the two signs and both coordinate orders. Each image has half the original mass, as in the construction.

For a band ending at $h$, clip each triangle by $x\le h$. [layers.py](layers.py) carries the original marked barycentric coordinate $\beta$ along each edge, interpolating at crossings. Split the resulting polygon into a fan. For a subtriangle $T'$ of an original marked triangle $T$ of mass $m$, put a mark in turn at each vertex $w$ with weight
$$
 m\,\frac{|T'|}{|T|}\,\beta(w).
$$
These weights give the restriction of the density exactly almost everywhere by affine interpolation. Apply the eight transformations. All geometric operations use the ordered cubic field. Positive area and orientation are checked when pieces are retained. The total mass is nonincreasing as the prefix shrinks.

We want the projection of the lower semicontinuous density given by open original triangles and the open prefix. The piecewise implementation need only agree almost everywhere in the plane. For any fixed slope its projected integral agrees almost everywhere in the offset, by Fubini. At other offsets the desired projection is bounded above by the liminf from either side, by Fatou's lemma. Thus an upper bound on the interior of an offset bin also bounds both endpoints. Artificial edges from the fan create no gap.

## 2. Slope and offset table

The input supplies each vertex coordinate rounded outwards and each **three times mass** rounded upwards on scale $S=10^{11}$. [The field enclosure](../checkerboard/wide/universal.py) first isolates the algebraic generator at scale $10^{60}$ and uses outward boxes on scale $10^{13}$. [radon.cpp](radon.cpp) partitions both slope and nonnegative offset into $N=4800$ equal bins on $[0,1]$. Negative offsets are reflected by symmetry. For a slope bin $[j/N,(j+1)/N]$, enclose each projected knot $u+tv$ by the extreme corner values and round outwards. Call the intervals $[L_i,H_i]$. The full span is at least $\max_i L_i-\min_i H_i$, checked positive whenever needed.

Try all orders of the three vertices not ruled out by their intervals. For an ordering $l\le r\le s$ use both the left span and its reflection. On the left span, with offset $z$, write
$$
 X=(z-l)/(r-l),\qquad Y=(z-l)/(s-l).
$$
The [projection formula](../checkerboard/wide/solid.md) has prefactor $3m/(s-l)$ and respective factors $X(2-X-Y),X^2,XY$ for marks at $l,r,s$. Repeated knots have an empty span on the repeated side. Bound the prefactor by the upper numerator over the lower span. For $X,Y$ each quotient increases with $z$ and decreases with either knot while $z$ lies between those knots. Use the upper offset and lower knots to bound it above, capped at one. A nonpositive denominator for this bound permits one. Use the reverse endpoints to bound $Y$ below, falling back to zero if necessary. These bounds remain valid if extreme choices leave the span, by extending the quotient as zero below and one above it.

Writing $X_+$ for the upper bound and $Y_-$ for the lower, bound the first factor by maximizing $x(2-Y_--x)$ on $[0,X_+]$, using its vertex if inside. Use upper endpoints for both other factors. Take the maximum over possible orders and spans per triangle and add over the triangles. All quotients are rounded in the indicated direction at scale $P=2^{20}$, with positive products rounded up. The resulting entries are checked to lie in $[0,40P]$. The table holds a simultaneous bound for every point of each slope and offset bin, in units of $1/P$.

## 3. Pivot cover

By symmetry work in $0\le Y\le X\le1/2$. In units of $1/1000$, the original sector triangles are checked vertex by vertex to lie in one of the following three convex polygons before reflection. For the first two $y$ is nonnegative.

* $228\le x\le379$, $x-y\le331$, $457\le x+y\le789$.
* $410\le x\le500$, $x-y\le331$, $457\le x+y\le789$.
* $378\le x\le411$, $-64\le y\le64$.

The counts are 57, 76 and 42. The last polygon is symmetric in the sign of $y$. Use $X=x,Y=|y|$ after division by 1000. In each of 19 radial bands start with the closed squares $[i,i+1]\times[k,k+1]$ divided by 32, $0\le k\le i<16$. Omit a square only if it cannot meet the band and supported sector. For the diagonal, the closed squares with $k=i$ cover the boundary, also after refinement.

At each slope bin bound each of $X\pm tY,Y\pm tX$ on the full square by the endpoint extrema. Fold its range by absolute value and query the largest table entry over all intervening offset bins. For an interval of $u$ consecutive indices the two overlapping blocks of length $2^{\lfloor\log_2 u\rfloor}$ starting at its left end and ending at its right end cover the interval. Their maxima are precomputed by doubling.

Accumulate the sum of the squares of the four resulting integer bounds over all slopes and separately over bins $j<900$ or $j\ge2820$. The latter covers exactly $J$ up to endpoints. If a score is $V$, the corresponding integral in (1) is at most $0.608 V/(N P^2)$, since $6/\pi^2<0.608$ by the rational Machin bound. Accept only if both comparisons with 7 and 3 are strict. Otherwise subdivide into four. Failure to finish the tree yields an error. Score comparisons use signed 128-bit integers. Intermediate signed operations are protected by overflow traps. Only the diagnostic hash intentionally wraps modulo $2^{64}$.

Each layer of [cover.txt](cover.txt) starts with the SHA-256 of the corresponding text table and a header. Each subsequent data line reports the dyadic denominator, number of processed cells, number subdivided, maxima of the two scores among accepted cells, and the digest. The sum of processed cells is 6,556 with 5,563 terminal cells, counting screened squares as terminal. This gives $4(5563)=3(6556)+19(136)$, and every layer terminates with no subdivision pending. The recorded maxima imply the [two bounds](directions.md#4-exact-verification-of-the-angular-bounds).
