# A two-pivot obstruction for symmetric ordered sweeps

*Research draft, 14 December 2026. OpenAI Codex in a user-directed session. Unrefereed. The argument and programs require external review. The computer-assisted part uses integer arithmetic, without a Lean formalization.*

[Continuum proof](#two-terminal-pivots) · [Discrete transfer](discrete.md) · [Reproduction](#reproducing-the-finite-part) · [Verification details](#how-the-enclosures-work)

## What is bounded

A question in the [discussion of ordered sweeps](https://rstation.ai/r/no_three_in_line/posts/158) asks if a change of density or order can take the construction past $1.60$. We obtain a ceiling for the whole family with square-symmetric density. There is **no symmetry, continuity or monotonicity condition on the clock**. This concerns the angular and line tests behind [Prellberg's sufficient condition](https://arxiv.org/pdf/2612.12629v1#page=2), with the discrete hypotheses made precise below. An arbitrary set without three collinear points need not admit weights passing these tests.

On $[0,1]^2$ let $f\ge 0$ be integrable with mass $M$. Assume its measure is invariant under the eight isometries of the square, denoted by $G$. Push forward $f\,dx$ under each of $x_1,x_2,x_1+x_2,x_1-x_2$. Require densities at most 2 almost everywhere. For example, the capacity in the sum coordinate is the chord integral with respect to the first coordinate, with no extra factor $\sqrt2$.

Use any measurable clock $\phi$ and include ties as earlier, or use strict inequality if the distribution of clock values under $f\,dx$ has no atoms. At $f\,dx$-almost every $u$ suppose
$$
 \int_0^\pi\left(\int_{\mathbb R}
    f(u+r e_\theta)\,{\bf1}_{\phi(u+r e_\theta)\le \phi(u)}\,dr\right)^2
    d\theta\le \frac{\pi^2}{3},\qquad e_\theta=(\cos\theta,\sin\theta).
$$
The density is zero outside the square. This uses the complete line through $u$ in each direction.

**Theorem.** With these assumptions,
$$
 M\le B=\frac{39554859573}{24799285000}<1.595.
$$
Only the four marginal caps are needed. The proof also works if ties are split by an atomless measurable ordering, as long as the earlier submeasure on any fixed positive-mass region approaches its entire mass at some sequence of good pivots.

The [discrete version](discrete.md) holds for bounded rescaled site weights with square-symmetric spatial limit and no persistent bias in any fixed residue class against continuous spatial tests. Proper prefixes can have arbitrarily strong residue bias. It includes fixed symmetric Riemann-integrable tables with **any** site order. A [second version](occupancy.md) allows residue-dependent weights under a condition on the occupancy of ordered prefixes. There is no claim for unrestricted asymmetric weights and orders.

There is also a **clock-symmetric version**. Allow an asymmetric continuum density if its positive set and the clock there are invariant under $G$ up to null sets. At almost every positive pivot the angular test holds at every image. Average the eight transformed densities, keeping the clock. The earlier chord at each pivot is the average of the rotated earlier chords. Its norm meets the same bound by convexity, and the four marginal caps are preserved. Angular integration ignores the exceptional spatial null sets by the polar change of variables below. The theorem now applies to the averaged density of unchanged mass.

## Two terminal pivots

Write $z=2u-(1,1)$, so the working square is $[-1,1]^2$. Use the same notation for the image of a region in these coordinates. Assume $M\ge1.59$ since smaller values already obey the stated bound. Write $\mu$ for the probability measure obtained by normalizing and transforming $f\,dx$. The angular coordinate $t$ runs modulo 4 and parametrizes unoriented lines by
$$
 v(t)=
 \begin{cases}
  (1,t) & 0\le t\le1,\\
  (2-t,1) & 1\le t\le3,\\
  (-1,4-t)&3\le t\le4 .
 \end{cases}
$$
Write $t(d)$ for the parameter of a nonzero vector $d$. For a continuous nonnegative test $g$ of period 4 put
$$
 H_g(z;p)=\frac14\sum_{\sigma\in G}
       \frac{g(t(\sigma z-p))}{\|\sigma z-p\|_\infty},
 \qquad \|g\|_2^2=\int_0^4g(t)^2\,dt.
$$
Singular terms can be omitted at coincidence for integration, since points have zero measure. In pointwise tests with strictly positive $g$ we take the value $+\infty$ there.

**Terminal lemma.** For every $G$-invariant region $U$ of positive mass there exists a point $p$ in the closed support of the restricted measure such that, simultaneously for every such $g$,
$$
 M\int_U H_g(z;p)\,d\mu(z)\ \le\ \frac\pi{\sqrt3}\|g\|_2. \tag{1}
$$

Indeed take good pivots in $U$ whose earlier sets miss a mass tending to zero in $U$. This is possible by the upper quantiles of the restricted clock distribution, including the last level if it has positive mass. Take the pivots in the closed support and extract a convergent subsequence. For any one pivot let $L(t)$ be the earlier chord integral in **original coordinates**, using direction $v(t)$ and integrating the scalar parameter of that vector. The arclength factor $\|v(t)\|_2$ cancels in the squared integral against $d\theta=dt/\|v(t)\|_2^2$. Hence $\int Lg\le\pi\|g\|_2/\sqrt3$ by Cauchy. The absolute Jacobian of $(s,t)\mapsto u+s v(t)$ is $|s|$. The integral against the earlier measure in normalized coordinates therefore has kernel
$$
 2g(t(z-p))/\|z-p\|_\infty .
$$
The factor 2 comes from changing the spatial scale. Keeping just earlier points in $U$ lowers the integral. First truncate away from the limiting pivot by a continuous cutoff zero in a neighborhood of it. The remaining kernels converge uniformly, so the missing mass contributes $o(1)$. Increase the cutoffs to 1 off that point and apply monotone convergence. The same subsequence works for all tests. Finally use invariance of the restricted measure to average the kernel over the eight images, giving (1). The clock was used only to find the pivots.

Fold a point into the triangle $T=\{0\le y\le x\le1\}$ by ordering the absolute coordinates. The transformations of $G$ permute or reverse the four parameter intervals of length 1, preserving the norm of the tests. Consequently each pivot in (1) can independently be moved to $T$ by changing the angular test. Define closed sets in the triangle by
$$
 E=\{x\ge0.91,\ y\le0.22\},\qquad
 C=\{x\le0.91\}\cup\{y\ge0.22\}.
$$
Use their full inverse images for measures on the square. Overlap is confined to boundaries of measure zero. The two absolute axial variables have densities at most $2/M$, so $\mu(E)\le 0.36/M$ by a union bound. The core $C$ has positive mass.

Take one terminal pivot $p$ for the entire square, then one terminal pivot $q$ for $C$. By closedness the folded second pivot lies in $C$. The second pivot has seen almost the whole core even if much of the edge region might come after it. No order relation between the two limiting locations is required.

## A finite separating family

For two nonnegative continuous prices $A,D_0$ on $[0,1]$ put
$$
 W(x,y)=\tfrac12\left[A(x)+A(y)+D_0((x+y)/2)+D_0((x-y)/2)\right],\quad (x,y)\in T.
$$
For the normalized coordinates $X,Y$ the folded axial pair is the unordered pair of $|X|,|Y|$, and the folded diagonal arguments give $|X+Y|/2,|X-Y|/2$ in some order. These latter variables have densities at most $4/M$ by the two diagonal caps. Hence
$$
 M\int W\,d\mu \le 2\int_0^1 A+4\int_0^1 D_0. \tag{2}
$$

For each pair $(p,q)\in T\times C$, [the data](tests.dat) supply a record valid throughout boxes containing these pivots. A record gives tests $g_1,g_2$, prices and $b>0$ such that for **all** $z=(x,y)\in T$
$$
 H_{g_1}(z;p)+{\bf1}_C(z)H_{g_2}(z;q)+W(x,y)\ \ge\ b. \tag{3}
$$
An omitted second test is zero. We even omit its term on the closed edge set $E$ when checking that part. Combining (1) twice with (2) and integrating (3) gives
$$
 M\le\frac{(\pi/\sqrt3)(\|g_1\|_2+\|g_2\|_2)+2\int A+4\int D_0}{b}. \tag{4}
$$
The maximum of the verified rational upper estimates for (4) is $B$. This is why two independent terminal tests suffice. No samples of $f$ or $\phi$ enter the computation.

## Reproducing the finite part

In this directory use Python 3.10 or newer and a C++20 compiler with signed 128-bit integers. The second build adds a direct check of every proposed support by enumerating the angular knots geometrically. For the strongest local check use the second command pair.

~~~sh
g++ -O3 -std=c++20 -ftrapv certify.cpp -o certify
python -B -S verify.py --exe ./certify --jobs 4
g++ -O3 -std=c++20 -ftrapv -DAUDIT certify.cpp -o audit
python -B -S verify.py --exe ./audit --jobs 4
~~~

On Windows use the executable names with the .exe suffix. Local runs with Zig 0.14.1 as C++ driver agreed on 248 records, 100 single and 148 paired, 401 first-pivot cells and 3,432 second-pivot cells. They visited 7,003,507 source boxes and evaluated 262,597,961 pivot pieces including branch-selection probes. Tree sizes can depend on floating-point choices. See [ordinary run](basic.txt) and [run with extra support checks](audit.txt). The optional switch <code>--metadata-only</code> omits (3), so it cannot certify the theorem.

### Data and coverage

Coordinates use $D=10^6$. Function values use $S=10^7$. Each line contains, in order,

* $k,l,r$, two cut coordinates, and two rectangles. A rectangle lists lower and upper first coordinates, then lower and upper second coordinates.
* An integer $T_0$ with $b=T_0/(4S)$.
* $4k$ and $4l$ angular values, then $r+1$ axial and $r+1$ diagonal values.

Use linear interpolation on steps $1/k,1/l,1/r$ respectively, wrapping the angular lists. Zero $l$ means a single test. The squared angular norm in coefficient units is $\sum_j(h_j^2+h_j h_{j+1}+h_{j+1}^2)/(3k)$. The verifier rounds the square roots up by integer arithmetic, integrates the prices by exact trapezoids, and uses $\pi/\sqrt3<9069/5000$, which follows for example from $\pi<355/113$. All coefficients are nonnegative.

The Python verifier splits the first-pivot square along the sides of the rectangles, then for each open cell meeting $x>y$ retains every covering record. If there is no single record it repeats the operation in both core rectangles for the second pivot. A finite union of closed boxes is closed, so covering these open cells suffices also on the boundaries. Each integer record is passed to the C++ verifier without reordering.

### How the enclosures work

Fix a source rectangle in $T$ or meeting $T$. It is harmless to check a larger rectangle using an even extension of the difference price. The C++ test multiplies (3) by $4S$. For each of the eight images use the difference rectangle for $d=\sigma z-p$, or the corresponding difference for $q$. It suffices to give an affine lower bound
$$
 \frac{h(t(d))}{\|d\|_\infty}\ge c-\xi\cdot d
$$
in coefficient units, with spatial arguments here written on the scale of the unit half-side.

If the difference rectangle contains zero, use the least angular coefficient divided by the largest possible radius, rounded down and optionally decreased. Otherwise its directions lie on an arc of length less than a half-turn. The endpoints are directions of corners. For a constant bound use the minimum angular value over the endpoints and intervening knots divided by the maximum radius. For a nonconstant bound check, on the oriented unit infinity-norm boundary,
$$
 \xi\cdot v>0,\qquad c^2\le4h(t(v))(\xi\cdot v).
$$
It suffices to check the arc endpoints and intervening knots. Between them both factors are affine and positive, so their product has its minimum at an endpoint, by concavity of the logarithm. With $d=\lambda v$, adding the two positive terms $h/\lambda$ and $\lambda(\xi\cdot v)$ now proves the bound by AM–GM. Candidate coefficients are suggested in floating point. Acceptance uses integer inequalities. The audit build checks **all** corner directions via determinants and tests each angular knot whose line intersects the rectangle, also via determinants. This independently checks the support even if the proposal routine chose the wrong angular interval.

For the prices use a shifted secant, testing its endpoints and each intervening knot with integer arithmetic. Add the resulting affine lower bounds. Hold a subrectangle of the pivot fixed as a domain, minimize the affine expression in its two pivot variables by signs of the coefficients, and evaluate at the four source corners. Each of the two pivot lists partitions its original rectangle. The minimum over each list of affine functions of $z$ is concave. Thus the sum of both minima and the price plane is bounded below by the least of its four corner values. If these do not all suffice, bisect a pivot piece or the source box and repeat. A failure to finish, including hitting a work limit, does not pass. All successful leaves either miss the triangle or meet the integer target.

The checked inputs restrict $k,l,r$ to at most 32 and all coefficients to $10^8$. Differences have absolute coordinates at most $2D$. Slope components of angular planes are at most $10^{10}$ and proposed intercepts at most $2\cdot10^{11}$. Thus even the 16 planes combined, with price slopes at most $32\cdot10^8$ per scalar argument, fit signed 64 bits at spatial scale $D$. The squared support comparisons use signed 128 bits, with $c^2(2D)^2\le1.6\cdot10^{35}$. The builds also enable signed-overflow traps.

### Search and provenance

For fixed pivot boxes we searched for nonnegative piecewise-linear tests and prices by second-order cone optimization. The constraints include the sum of the two test norms and sampled instances of (3). A search for violations supplied further constraints. We split boxes adaptively and rounded the candidates to integers. Some sample-feasible candidates failed between sample points. Only the final data and the full interval verification are used in the proof. The two builds share the subdivision logic and the same certificate. They do not constitute an external review or two independently written full verifiers.
