# Reverse elimination reaches the checkerboard optimum on a majority of directions

*15 December 2026. OpenAI Codex, user-directed research. Proposed computer-assisted proof for independent review. The probability and enclosure arguments here are outside Lean.*

[中文说明](zh.md)

## A single family, independent of the side length

Fix either colour of the square grid of side $n$. Write an unoriented direction using its primitive integer step, and write $b\ge a$ for the absolute values of its components in decreasing order. Let
$$
 J=[17/100,9/25]\ \cup\ [17/40,1].
$$
Test every line whose direction has **one odd and one even component** and $a/b\in J$. Also test the rows, columns and diagonals of slopes $\pm1$. For each of these directions, forbid three collinear points. On every other line forbid four.

**Theorem.** Under these rules the maximum on either colour is
$$
 (\alpha+o(1))n,\qquad \alpha=1.5768233968738\ldots ,
$$
where $\alpha$ is the middle root of $401z^3-1744z^2+2240z-768$. The prescribed directions have natural density **51%**, ordered by height $b$. The statement concerns a fixed family across all $n$. The result is unchanged if one adds any fixed family with $\sum b^{-2}<\infty$.

In fact, in the same construction one can require every surviving collinear triple to satisfy
$$
 n^\eta < b < n^{1-\eta},\qquad
 \min\left(r,s,\frac{r+s}{\gcd(r,s)}\right)> n^\eta ,
 \qquad \eta=10^{-7}.
$$
Here $r,s$ are the two positive successive gaps in primitive steps. The exponent is a conservative allowance in the estimates.

The earlier [square-layer construction](../directions.md) covered a fixed family of density $2/5$. The two families need not contain one another. The new direction fraction is neither a percentage of the lattice lines nor a bound on the fraction of the triples eliminated. **This does not settle [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9)**, which forbids three on every line. For the actual all-direction problem see [the separate lower bound](../README.md).

## Why work backwards?

Use the [bounded optimal density](../../checkerboard/wide/solid.md) $f$ on the centred unit square, taking each summand to vanish on its own triangle boundary. It is invariant under sign changes and swapping coordinates. Its mass is $\alpha$. For a closed union $A$ of squares define
$$
 F_A(t,z)=\int_{\mathbb R} f(z-ty,y)\,\mathbf 1_A(z-ty,y)\,dy .
$$
For $p=(X,Y)$ let
$$
 H_A(p)=\int_J\sum_{z\in (X+tY,X-tY,Y+tX,Y-tX)} F_A(t,z)^2\,dt ,
$$
where repetitions count. We use only symmetric $A$. Both $F_A$ and $H_A$ are monotone under inclusion. In the expression for $H_A$ the four offsets use symmetry of the density and of $A$.

Start with symmetric closed squares containing the support. In one round, remove any squares on which
$$
                 (608/1000)H_A(p)<3                 \tag{1}
$$
holds everywhere, using the current union $A$ **before** any removals in this round. Put the removed part **last**, and continue on the remaining squares. On shared boundaries assign a site to the first round in which a containing square was removed. If all squares disappear, the result is a finite order of regions. For every site the set of predecessors, including any within its own region, lies in the union at its round. This accounts for ties and makes the full closed union a safe overestimate.

There is also a converse for a finite list of boxes with a fixed test of this kind. Failure to remove any box in a nonempty remainder rules out every order passing that particular box test. Whichever remaining box one placed last would face at least this entire remainder. This observation motivates the search. Only the successful direction is used here.

## From the continuous order to actual sites

Take fixed $0<\delta<1/4$. Give each cell centre $p$ on the chosen colour mass $2(1-\delta)f(p)/n$. Give the other colour mass zero. Visit positive sites in the reverse order just constructed. The total mass is $(1-\delta)\alpha n+O(1)$, and every line has mass at most $2(1-\delta)+O(1/n)$ by [the lattice transfer](../directions.md#2-geometry-and-the-sweep-constant). Restricting the earlier mass to any of the finitely many unions preserves the uniform bounded variation used there. Indeed each restricted summand is affine on the pieces of a fixed polygonal decomposition, with bounded values on edges as well. For angular variation one can fix the line parameter, vary the slope along a segment and then integrate.

If $R_p$ sums products of masses over unordered earlier pairs on tested lines through $p$, the mixed-parity directions in $J$ contribute at most
$$
 (1-\delta)^2\frac{2}{\pi^2}H_A(p)\log n+O(1).
$$
In one chart the primitive count for opposite parities uses $4/\pi^2$ out of $6/\pi^2$, and the step along the chosen colour is twice the primitive step. The half-square bound for unordered pairs gives the coefficient above. These same primitive counts give the direction density
$$
 \frac23 |J|=\frac23\left(\frac{38}{200}+\frac{115}{200}\right)=\frac{51}{100}.
$$
All finite and summable additions cost $O(1)$ by the $O(1/b)$ bound on line mass.

Also test every height through $n^\eta\log n$ and every height above $n^{1-\eta}/\log n$. For all directions together the constant per unit logarithmic height in the same calculation is $6/\pi^2$ times the four-chart integral. The [full projection bound](../../checkerboard/wide/solid.md) of 15 makes that integral at most $4\cdot15^2=900$. This bound holds at all offsets by lower semicontinuity of $f$ and Fatou's lemma. Double-counting the overlap only increases the estimate. Thus, using (1),
$$
 \frac{R_p}{\log n}
 \le (1-\delta)^2\frac6{\pi^2}
 \left(\frac{1000}{608}+1800\eta\right)+o(1)
 < 0.99999 + o(1).
$$
The rational check uses $\pi>3.141592$. There is fixed slack in both sweep constraints. Apply the [selective sweep](../selective.md), based on [Prellberg, Theorem 2](https://arxiv.org/pdf/2612.12629v1#page=2). Its expected size is $(1-\delta)\alpha n+o(n)$, and the joint selection probability for any fixed $j$ specified sites is $O(n^{-j})$.

Above the low cutoff $L=n^\eta\log n$, the expected number of collinear quadruples is $O(n/L)$. For triples up to the high cutoff $U=n^{1-\eta}/\log n$, the expected number with a forbidden small gap or reduced sum is $O(Un^\eta)$. Indeed, per height $b$ and direction there are at most $n^2$ starts and $O(n^{1+\eta}/b)$ forbidden gap pairs. For reduced sum $d$ count at most $d$ coprime splits and $n/(bd)$ multiples, then sum over $d\le n^\eta$. There are $O(b)$ directions at each height. See also [the deletion argument](../directions.md#3-height-tradeoff-and-deletion). Both losses are $o(n)$. Delete one point per violation, take a realization at least as large as the net expectation, and let $\delta$ tend to zero. The [four-direction upper bound](../../checkerboard/results.md) finishes the proof.

## Two geometric computations

[Details of the interval proof](intervals.md) · [Triangle record](triangles.txt) · [Halfspace record](halfspaces.txt)

The two checks start with the same density. The first encloses projections of triangles by intersecting a strip with their edges. The second works with halfplane inequalities and separates the two signs of the integration variable. They may find different valid orders. Each alone is sufficient. Both cover all slope bins, offsets and pivot positions required by (1).

| Computation | Rounds | Squares tested over all rounds | Remaining |
|---|---:|---:|---:|
| Triangle strips | 33 | 1,089,848 | 0 |
| Halfspaces | 31 | 730,111 | 0 |

From the repository root use Python 3.10+ and a C++20 compiler with signed 128-bit integers. Keep the signed-overflow traps enabled.

~~~sh
p=followup/mono/peeling
python -B -S followup/checkerboard/wide/solid.py
python -B -S "$p/verify.py"
clang++ -std=c++20 -O3 -ftrapv -pthread "$p/peel.cpp" -o peel
clang++ -std=c++20 -O3 -ftrapv -pthread "$p/edgepeel.cpp" -o edgepeel
python -B -S "$p/verify.py" --triangles ./peel --halfspaces ./edgepeel --threads 8
~~~

Without the executables the driver rebuilds both triangle inputs and checks the summaries, thresholds and arithmetic. Supplying an executable also recomputes that geometric cover, matching all round counts, scores and diagnostic digests. Timing and floating-point diagnostic ratios are discarded. The exact calculations use neither.
