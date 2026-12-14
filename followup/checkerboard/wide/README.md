# Testing every slope costs only a bounded amount in the fractional problem

**Research draft, 14 December 2026.** Mathematical derivation and code by OpenAI Codex in a user-directed session. Independent scrutiny is needed. [中文说明](zh.md) · [Actual points for higher capacities](integer.md) · [Verifier](universal.py) · [133 triangles](wide.txt)

**Sharper result.** A [bounded density supported on triangles](solid.md) allows [an error of order $1/n$ in total weight](finite-rate.md). The latter proof gives explicit upper bounds including a strict deficit of at least $1/(3n)$ on even boards. The earlier argument below gives an explicit lower bound with an absolute constant for all $n\ge72$.

## Result

On one colour of the $n$ by $n$ checkerboard, write $P(n,\varepsilon)$ for the largest total of nonnegative weights with sum at most two on **every** line. A separate site cap of one is optional. For either convention and either colour we obtain

$$
 P(n,\varepsilon)=\alpha n+O(1),\qquad
 \lambda_\infty=\lambda=\alpha=1.5768233968738\ldots .
$$

Here $\alpha$ is the middle root of $401z^3-1744z^2+2240z-768=0$. The constants $\lambda$ and $\lambda_\infty$ are the continuum optima for the [four basic forms](../README.md) and [all primitive integer forms](../all.md). Since $P$ is bounded above by the four-direction LP, the upper estimate follows from the [four-direction result](../exact/README.md), based on [Prellberg](https://arxiv.org/pdf/2605.09215v2#page=10) and [Aujla, Prellberg and Sandhu](https://arxiv.org/pdf/2609.12340v2#page=3).

For **distinct points** and any fixed finite set of directions including the axes and both diagonals, the optimum is $\alpha n+o(n)$. Indeed every fixed cutoff in [§6 of the companion note](../all.md) has $\lambda_\infty\le\lambda_T\le\lambda$, hence $\lambda_T=\alpha$. Enlarge the finite list to such a cutoff to get a lower bound and use the four directions for the upper bound. Irrational slopes meet at most one lattice point on any line.

This leaves [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) open. Any strict loss in its leading coefficient would have to involve integrality and a family of directions that grows with the board.

## 1. Constructing the measure

Use [§§2–6 of the exact construction](../exact/README.md) with [wide.txt](wide.txt) in place of the old triangle table. Keep the **spherical** part of mass $h$. The four segments in the Lean proof serve a different purpose and would put positive mass on individual lines. The new table gives 133 positive masses $M_i$ summing to one, with the same weights $3\beta_0$ relative to uniform probability on each triangle. The three projection identities for the triangle part are checked on 53 knot intervals by 159 exact evaluations over the cubic field. They give the old four bounds and the same mass $4(m+h)=\alpha$.

For an additional primitive normal we may assume $a>b>0$ by symmetry. Its density cap is $C=1$ for two odd coefficients, $C=2$ otherwise. We prove the additional bound $19/a$ as well.

Write $U,V$ for the square coordinates. The centered form $a(U-1/2)+b(V-1/2)$, after the eight symmetries, has a projection measure obtained by adding eight images of **half** the folded measure. The eight maps are

$$
 u(1-x)+v y,\qquad (u,v)=(\pm(a+b)/2,\pm(a-b)/2)
$$

and their interchanges, with independent signs. This follows by expanding the two centered coordinates $(x+y-1)/2,(x-y-1)/2$ and using the factor $4/8$. The code carries $2u,2v$ as integers. The result is symmetric about zero with support in $[-(a+b)/2,(a+b)/2]$.

For the spherical part the minimum and maximum of the two sphere coordinates can be replaced by the unsorted pair **in the sum**, because the interchange of $u,v$ is included. For each resulting summand the center, half-width and density are

$$
 \frac{(1-p)(u+v)}2,\qquad \frac{h\sqrt K}4,\qquad
 \frac1{\sqrt K},\qquad K=16(u^2+v^2)-28uv.
$$

Indeed the two unit vectors have dot product $-7/8$, the linear combination has norm $\sqrt K/4$, and the mass is $h/2$. We have $K=a^2+15b^2$ or $15a^2+b^2$. The eight densities together are at most $8/a$.

For triangle $i$ project its vertices to $u(1-p-mT_j)+vmV_j$ and sort them as $l\le r\le s$, keeping track of the first, marked vertex. Nondegeneracy implies $s>l$. For $l<t<r$, put $X=(t-l)/(r-l)$ and $Y=(t-l)/(s-l)$. The [slice formula](../exact/README.md) gives the contribution

$$
 \frac{3mM_i}{2(s-l)}\,F,\qquad
 F=X(2-X-Y),\quad X^2,\quad\text{or}\quad XY
$$

according as the mark is first, second or third. Each factor lies in $[0,1]$, since $X(2-X)\le1$. Reflect the knots and $t$ for the other open span. Endpoints and repeated knots introduce no atoms.

## 2. Certifying the infinitely many normals

[universal.py](universal.py) uses integers throughout. The root $w$ is bracketed in $(4,5)$ by adjacent multiples of $10^{-60}$ using the sign of its increasing cubic there. For each field element, bound the linear and quadratic terms separately at the endpoints, then round outwards at scale $Q=10^{13}$. All interval sums, products, ratios and square root bounds below use outward rounding. Every division used for an upper estimate requires a positive denominator.

**All angles.** Normalize $a=1$, put $t=b/a$, and split $[0,1]$ into 64 equal closed cells. In a cell each projected vertex is affine in $t$. Its two endpoint enclosures give an enclosure $[L_j,H_j]$ for the whole cell. Thus

$$
 s-l\ge \max_j L_j-\min_j H_j,\qquad
 [l,s]\subseteq[\min_j L_j,\max_j H_j].
$$

For each of the $64\cdot8\cdot133$ terms the first bound is positive. On the second interval place the upper height from §1 using this lower span and $F\le1$. Sweep endpoints with starts before ends at a tie. The maximum sum of covering heights over all cells is at most $107596638503021/10^{13}<11$. Restoring scale and adding the sphere gives $19/a$, sufficient whenever $aC\ge19$.

**Remaining angles.** Exactly 50 coprime pairs with $a>b>0$ have $aC<19$. For each pair bisect $[0,(a+b)/2]$ adaptively, keeping both closed children. On each test interval include the full height of each sphere term whose outward support meets the interval. For a triangle include every vertex ordering consistent with the enclosures and both reflected cases. Discard a span only if it cannot meet the test interval. Use the largest of its possible factor bounds. For instance on $[i,j]$ the first factor is bounded by

$$
 \min(1,X_{\rm hi}(2-X_{\rm lo}-Y_{\rm lo})).
$$

The ratios use the smallest possible positive denominator for an upper bound, the largest for a lower bound, and clipping to $[0,1]$. If positivity of $r-l$ is uncertain, use $F\le1$ or $XY\le Y$. This includes repeated knots. Keep a leaf only when the summed upper bound is at most $C$. Failure to certify at mesh size one unit raises an error. The calculation terminates with 616 leaves. Only density bounds almost everywhere are needed.

**Cross-check by polynomial maximization.** [sweep.py](sweep.py) checks these same 50 directions by a different calculation. It shares the cubic field and construction parameters with the first check. It expands each half of each triangle density into three polynomial coefficients and adds their changes at the two endpoints. For the spherical terms, bracket $\sqrt K$ by its integer floor at scale $10^{20}$ and the next grid value, rounding radius and height upwards. All enlarged sphere endpoints are now in the cubic field. Sweep the exact sorted breakpoints over the entire line, computing the maximum of each quadratic on its closed span by checking both endpoints and any interior concave vertex. This tests 14,868 open spans with both one-sided limits. The highest certified fraction of capacity is at most $989988941/10^9$, for $(3,1)$. The check includes an exact return of all three running coefficients to zero.

**Negative control.** Running the polynomial sweep with the original 120 triangles and the same spherical part, this time rounding both sphere radii and heights **down**, gives one-sided densities above $1.227$ at $(3,1)$ and above $2.049$ at $(2,1)$. A strict overload at a one-sided limit persists on an open subinterval by polynomial continuity. Thus the change of table is essential for this particular extension of the earlier construction. Neither extra direction is required for the original four-direction theorem.

Together with §1 this proves $\lambda_\infty\ge\alpha$. The construction is explicit. Numerical optimization helped select a support by adding constraints at offending offsets, especially for $(3,1)$ and $(2,1)$. The proof uses the stored algebraic masses and the exact and directed checks alone.

## 3. Bounded additive loss on the finite board

Here the decay $19/a$ removes the growing boundary loss of the general transfer. Fix $R=100$. For each primitive normal $(a,b)$ up to sign with $A=\max(|a|,|b|)\le50$, use one segment with step $v=(2/d)(b,-a)$, where $d=2$ for two odd entries and $d=1$ otherwise. Set

$$
 T=\left\lceil\tfrac12\sum_v\|v\|_\infty\right\rceil,\qquad
 s=n-1-2(T+101).
$$

Assume $s>0$. Scale the constructed square measure by $s$ in both length and mass, and translate to $[T+101,n-1-(T+101)]^2$. Convolve with a smooth probability supported inside $(-1,1)^2$, then each uniform probability on $[-v/2,v/2]$. Call the result $\nu$. Convolve once more with uniform probability on $[-R,R]^2$ to obtain density $f$. These operations preserve the projection caps and the bound $19/A$ for additional normals. The support lies on the board square.

Give each site of the chosen colour weight $2f(q)$. The two diagonal steps tile a fundamental parallelogram of area two, so the total weight is exactly $s\alpha$ by commuting these two convolutions to the end. For any short normal, commute its segment to the end instead. Summing over same-colour sites on a line gives twice the integral in the step parameter, at most $2(d/2)(2/d)=2$. Both arguments are detailed in [the transfer proof](../README.md#3-from-the-square-to-either-colour). The first marginal cap gives $2f(q)\le 2/R$.

Now take a line with $A>50$. The squares of radius $R$ in the maximum norm about its sites lie in a strip of width $2R(|a|+|b|)\le4RA$ in **form values**. Their multiplicity is at most $1+2R/A$ by the coordinate of largest step. Integrating their indicators against $\nu$ bounds the line sum by

$$
 \frac{2}{4R^2}(1+2R/A)\,4RA\frac{19}{A}
 =\frac{38}{R}+\frac{76}{A}<2.
$$

All lines through at least two lattice sites have a primitive integer normal. The individual cap handles the rest. Thus $s\alpha\le P(n,\varepsilon)\le(n+1)\alpha$, proving the assertion. The constant here is deliberately coarse.

## 4. A smaller explicit constant

The preceding proof already suffices for convergence. A chord-length estimate gives a stronger finite statement for every $n\ge72$,

$$
 (n-71)\alpha\le P(n,\varepsilon)\le(n+1)\alpha .
$$

Keep step segments for just the four basic directions and the sign changes and interchanges of the normals $(2,1),(3,1)$, identifying opposite normals. There are 12 directions in total. The segments together extend each coordinate by at most 12 on either side. The basic steps contribute 2, the four steps from $(2,1)$ contribute $(2+2+4+4)/2=6$, and those from $(3,1)$ contribute $(1+1+3+3)/2=4$.

Use a final square of radius $R=24$. For any sufficiently small $\eta>0$ dilate the measure to a square of side $s=n+1-2(12+R+\eta)=n-71-2\eta$ centered at the board center, scaling the mass by $s$ as well. Use a smooth preliminary probability supported inside $(-\eta,\eta)^2$. As before let $\nu$ denote the result after the step segments and before the final square. The final density is supported strictly inside $(-1,n)^2$, so sampling gives total weight $s\alpha$ on the board. The 12 directions satisfy the line bounds by the segment argument. Each site has weight at most $2/R$.

Fix a remaining primitive normal $w=(a,b)$, written after symmetry with $a>b>0$, and let $H$ bound its projected density for $\nu$. On the line $w\cdot q=y$ the spacing of same-colour sites in Euclidean distance is $C\|w\|_2$ for $C=1+(a+b)\bmod 2$. Write $L(t)$ for the length of the chord of $[-R,R]^2$ on the level $w\cdot q=t$, including length zero outside the square. Then

$$
 \int_{\mathbb R} L(t)\,dt=4R^2\|w\|_2
$$

by integration in orthonormal coordinates. For fixed $z$, count the sites of this line lying in the square centered at $z$. Their number is at most

$$
 \frac{L(y-w\cdot z)}{C\|w\|_2}
 +{\bf1}_{|y-w\cdot z|\le R(a+b)}.
$$

Integrate this bound against $\nu(dz)$ and multiply by $2/(4R^2)$. The resulting upper bound on the line sum is

$$
 2H\left(\frac1C+\frac{a+b}{2R}\right).
$$

For $aC\ge92$, the bound $H=19/a$ makes the expression at most $2(19/92+19/24)<2$. For $aC<92$ the additional check in [finite.py](finite.py) uses the same outward interval algorithm of §2. The two extra segment types retain the ordinary cap $C$. All other types must pass the **smaller** cap $2RC/(2R+C(a+b))$, rounded down on the integer grid. The run covers 1,275 primitive representatives with 4,463 subintervals, including the two extra segment types. This proves all line bounds. Letting $\eta$ decrease to zero gives the stated explicit estimate.

## Reproduction

Run these commands from this directory with Python 3.10 or later. No solver or external Python package is used.

~~~sh
python -B -S universal.py
python -B -S sweep.py
python -B -S finite.py
python -B -S ../exact/moments.py --wide
python -B -S ../exact/dual.py
~~~

The moment check uses a separate implementation of the three base projection identities. The [Lean project](../lean/README.md) can also use the new table. It proves the finite four-direction LP bounds and all three limits of Conjecture 1. The interval bounds in §2 and the all-slope arguments in §§3–4 remain outside Lean.
