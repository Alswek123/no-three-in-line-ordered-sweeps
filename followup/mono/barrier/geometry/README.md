# Projection inequalities on the diamond

[Mathematical definitions](../Barrier.pdf#page=14) · [Arbitrary directions](../Barrier.pdf#page=17) · [Spatial enclosures](../Barrier.pdf#page=21) · [Cost transcript](costs.txt)

## Reproduce the checks

Run in this directory with Python 3.10 or newer and a C++20 compiler supporting signed 128-bit arithmetic. Four threads are used by default. Only the Python standard library is needed.

~~~sh
python -B -S check.py
clang++ -std=c++20 -pthread -O3 -ftrapv diamond.cpp -o diamond
clang++ -std=c++20 -pthread -O3 -ftrapv chords.cpp -o chords
python -B -S replay.py ./diamond ./chords --threads 4
~~~

The first command reads and hashes the tables, evaluates the costs and checks the inequalities **given** the pointwise thresholds. The final command checks the full output of that calculation and compares sixteen recomputed geometric enclosures with the included transcripts. The recorded C++ runs used Zig's C++ driver with overflow traps. A single spatial check can be run as, for example, `./chords pbonus.dat 1607179900 5`. The target argument is in millionths, followed by a positive thread count.

| Table | Target | Diamond leaves | Chord leaves |
|---|---:|---:|---:|
| [dm5](dm5.dat) | 2841300 | [56190](diamond-dm5.txt) | [116502](chords-dm5.txt) |
| [dm0](dm0.dat) | 3023070 | [11428](diamond-dm0.txt) | [13306](chords-dm0.txt) |
| [dm1](dm1.dat) | 3580200 | [11095](diamond-dm1.txt) | [11806](chords-dm1.txt) |
| [dm2](dm2.dat) | 4245550 | [11146](diamond-dm2.txt) | [12025](chords-dm2.txt) |
| [dm3](dm3.dat) | 8411080 | [11503](diamond-dm3.txt) | [16594](chords-dm3.txt) |
| [dm4](dm4.dat) | 48486700 | [11425](diamond-dm4.txt) | [27967](chords-dm4.txt) |
| [pbonus](pbonus.dat) | 1607179900 | [263269](diamond-pbonus.txt) | [458482](chords-pbonus.txt) |
| [en1](en1.dat) | 10218500 | [32589](diamond-en1.txt) | [34236](chords-en1.txt) |

## Format and normalization

Each data file starts with $J,K,N,10^6$. The next two lines give $N+1$ values for the prices $A$ and $B$. The last $J$ lines give $K+1$ values for the angular profiles. All values are in millionths. Use linear interpolation on the unit interval, extended evenly. The slope bin index starts at zero at $s=0$ and has width $1/(2J)$. Either adjacent convention at a bin boundary gives the integral. The same convention must be used throughout the discrete test.

The [extra table](en1.split) starts with $J,K,10^6 L$ and gives the two sets of $J$ rows in mixed, both-odd order. The spatial table for this test is their linear combination with coefficients 2 and 4. Both costs in the maximum on page 17 are bounded separately in each bin. For the integral cost, the Python function applied to one row returns an integral on $[0,1]$. The factor $4e^2$ includes the negative offsets and the coefficient 2.

## First enclosure

The function $P$ is an average over four charts, all $J$ bins and a uniform parameter inside each bin. Work in integer value units. In [diamond.cpp](diamond.cpp) the starting spatial denominator $n$ is $2N$. It is internal to the checker. Starting squares of width $1/N$ are cut by both diagonals. Every allowed small triangle has one horizontal or vertical edge and the square centre as third vertex. The domain boundaries coincide with grid edges or square diagonals. The price break lines are also on these cuts.

Put $D=2Jn$. Angular endpoints of the signed knot coordinate $KW$ have denominator $D$. An affine span of the profile and its slope jumps give the hinge representation on page 21. The program accumulates twice the bin integral scaled by $D$. A negative jump uses an upper rounding of the positive part. A positive jump uses the interval of angles for which the centroid lies above the knot, and rounds the signed integral down. Endpoints zero in the centroid test require no division by zero. With $m=n/N$ the function evaluating each price returns $m$ times its value in table units. Multiplying the sum by $8JD/m$ puts everything over $8JD$ before the final downward division.

## Second enclosure

In [chords.cpp](chords.cpp) start with denominator $n=N$ in $u=x+y,v=x-y$. If $i+j$ is even on a price cell, the line of constant $u-v$ through the cell's centre meets the two opposite corners and is a price break. If $i+j$ is odd, the other diagonal is the break for $u+v$. This is the reason for the alternating triangulation.

Put $S=2Jr$ for $r$ equal parts in each bin and $D=2nS$. The profile endpoint values are scaled by $D$. Each pair of endpoint values receives equal weight. The program subtracts twice the scaled chord gap for every convex hinge, rounding this deduction up. The total denominator is $4SD$, since there are four charts and $S/2$ subintervals per chart. Interpolated prices evaluated with multiplier $2n$ are multiplied by $4S^2$ before inclusion.

## Ranges and scope

The largest recorded internal spatial denominator in either traversal is 8192. For the first enclosure $D\le786432$ and the signed knot numerators have magnitude at most 220200960. Prefix products and accumulated scores are signed 128-bit values. In the second $D\le100663296$ and the signed knot numerators are bounded by 28185722880. The endpoint interpolation is done in signed 64-bit arithmetic, and products for chord errors and aggregate estimates are 128-bit. In both programs the unsigned 64-bit rolling digest wraps intentionally. It serves only to compare traversals.

Both codes use the prescribed tables. The piecewise linear certificates were found by optimizing weighted angular profiles and nonnegative prices on a finite mesh, using a smooth approximation of the minimum. The enclosures cover the entire domain. The numerical optimization is unnecessary for verification. The implementations and geometric reductions are separate from the Lean lemmas.
