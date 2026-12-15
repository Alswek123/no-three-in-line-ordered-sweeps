# Optimal integer packings with many prescribed directions

Research draft, 14 December 2026. OpenAI Codex, user-directed research. This is a proposed extension of the [finite and summable direction results](../checkerboard/wide/integer.md). It uses a [variant of the ordered sweep](selective.md) and an exhaustive angular calculation. Neither this theorem nor the numerical enclosures here have a Lean proof. Independent review is pending.

**Update, 15 December.** [Reverse elimination](peeling/README.md) improves the fixed-family density to 51% with a different set of angles. A [finer full-angle computation](local/heights.md) improves the height budget below from $1/7$ to $1/5$ and the arbitrary direction exponent from $2/7$ to $2/5$.

For counts at fixed linear size, see the [height-cutoff formula](../count/cutoffs.md). It uses a smaller range of height exponents to obtain matching logarithmic estimates and concentration.

## 1. Results

On either colour of an $n$ by $n$ checkerboard, forbid four collinear points on **every** line. In addition forbid three on each horizontal, vertical and slope $\pm1$ line. We give several ways of prescribing further lines on which three are forbidden. In each alternative the maximum number of distinct sites is
$$
 \alpha n+o(n),\qquad \alpha=1.5768233968738\ldots ,
$$
where $\alpha$ is the middle root of $401z^3-1744z^2+2240z-768$. These results concern actual sets, and the upper bound is the [four-direction LP estimate](../checkerboard/lean/README.md). There is no restriction on how the colour varies with $n$. The little-oh is asymptotic, without an effective starting size here.

Represent a direction by an unoriented primitive integral step. Put $b$ equal to its largest absolute component (its height), and $a$ equal to the smaller one.

* **A fixed family of positive density.** Forbid three whenever the two components have opposite parity and
  $$
  a/b\in J=[0,3/16]\ \cup\ [47/80,1].
  $$
  These directions have density **$2/5$** among primitive directions ordered by height. One can add any fixed family satisfying $\sum b^{-2}<\infty$, including all integer slopes and their reciprocals.
* **Arbitrary directions.** One may prescribe **any** $n^{2/7+o(1)}$ or fewer directions, even changing them with $n$. In fact, any predetermined collection of lines is allowed if at most $n^{2/7+o(1)}$ of them pass through each site. One may additionally prescribe an arbitrary list of at most $n^{10/7+o(1)}$ individual lines with no local restriction.
* **Few exceptional directions.** One may forbid three in every direction of height at least $n^{6/7}$, leaving at most $O(n^{12/7})$ possible directions for collinear triples. In the same construction every remaining collinear triple must have both successive gaps greater than $n^{1/7}$ in primitive steps. If those gaps are $r,s$, we can also require $(r+s)/\gcd(r,s)>n^{1/7}$. In particular, no three selected points are in arithmetic progression.
* **Symmetric version.** One can instead require every collinear triple to have all four quantities $b,r,s,(r+s)/\gcd(r,s)$ greater than $n^{1/14}$.

The alternatives are separate optimizations. None excludes every collinear triple. In particular the argument does not settle [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9). The distinction between natural density, a weighted count of directions, and the number of grid lines matters here.

## 2. Geometry and the sweep constant

Use centred coordinates in $[-1/2,1/2]^2$. Take the [piecewise affine density](../checkerboard/wide/solid.md) $f$ of mass $\alpha$. Set each individual summand to zero on its own triangle boundary, keeping all the other summands. The resulting nonnegative function is lower semicontinuous, bounded and invariant under the square symmetries. Its line integrals obey the projection bounds at every offset, by Fatou's lemma. Its variation along any line has a common bound.

For fixed $0<\delta<1/4$ take masses
$$
 m_p=2(1-\delta)f(p)/n
$$
at the centres of cells of the chosen colour, and zero elsewhere. Order positive sites by increasing $X=\max(|p_1|,|p_2|)$, breaking ties arbitrarily. As in the [bounded-density rounding proof](../checkerboard/wide/rounding.md), the total mass is $(1-\delta)\alpha n+O(1)$ and every full line has mass at most $2(1-\delta)+O(1/n)$.

Write $Y=\min(|p_1|,|p_2|)$. For $X$ in a closed band $[l,h]$ use the density $f$ restricted to $X\le h$ as a majorant of the earlier sites. For its projection onto $u+tv$, let $F_h(t,z)$ denote the integral in the $v$ parameter over the line $u+tv=z$. It is even in $z$. For a measurable slope range $I$ define
$$
 B_h(p;I)=\frac{6}{\pi^2}\int_I
 \bigl(F_h(t,X+tY)^2+F_h(t,X-tY)^2
       +F_h(t,Y+tX)^2+F_h(t,Y-tX)^2\bigr)\,dt .
 \tag{1}
$$

We certify on 19 bands covering the support, for every such $p$,
$$
 B_h(p;[0,1])< 7,\qquad B_h(p;J)< 3. \tag{2}
$$
These inequalities use a closed prefix in (1). Replacing it by an open prefix affects only lines coincident with an edge of the clipping square, a null set of angular parameters at any fixed pivot. At common band boundaries either upper bound suffices.

Here is the normalization. Rotate the step to a primitive normal, which preserves $a,b$ and parity type. In any of the four charts for that normal the earlier mass on the line through $p$ is at most
$$
 \frac{2(1-\delta)}{s b} F_h(t,z)+O(1/n),\qquad t=a/b ,
$$
where $s=1$ for two odd entries, $s=2$ otherwise, and $z$ is the corresponding argument in (1). This follows by spacing the samples $sb/n$ apart and using bounded variation, also for ties. The squared functions in (1) have uniformly bounded variation in $t$. Indeed, parametrize the chord through $p$ by its short normal coordinate's complementary parameter, for example $(p_1-tu,p_2+u)$ with $|u|\le1$. At each fixed $u$ this point traces a segment as $t$ varies. There are finitely many affine pieces and clipping edges with bounded contributions. Integration in $u$ and squaring preserve the variation bound.

On each tested line the sum over unordered earlier pairs is bounded by half the square of the earlier mass. The cross terms and squared errors total $O(1)$ since there are $O(b)$ directions per height, up to $n$. By [the parity calculation](README.md#2-the-parity-factor), in one chart the coprime sum with weights $1/(sb)^2$ has leading coefficient $3/\pi^2$ times the angular integral and $\log n$. For opposite parities alone this coefficient is $(4/\pi^2)/4=1/\pi^2$. Multiplication by $2(1-\delta)^2$ gives exactly the prefactor in (1) for the full type, and one third of it for the opposite-parity type. For heights $L<b\le U$ the logarithm is $\log(U/L)$ by subtraction, with the same uniform $O(1)$ error. The directions of height one cost $O(1)$ separately.

Consequently the fixed family in §1 has earlier-pair sum at most $(1-\delta)^2 B_h(p;J)(\log n)/3+O(1)$. Any fixed summable family adds only $O(1)$ by the uniform bound on $F_h$. Its ordinary direction density claim follows by the same odd and unrestricted Möbius sums without the factor $b^{-2}$, giving a fraction $2/3$ for mixed parity and a factor $|J|=3/5$ for the two intervals. Explicitly the count before inversion is the corresponding arithmetic-progression length plus $O(1)$ per denominator. The summatory inversion error is $O(B\log B)$ through height $B$.

## 3. Height tradeoff and deletion

Alternatively fix $u,v\ge0$ with $u+v\le1/7$. Test every direction of height at most $L=n^u\log n$ or greater than $U=n^{1-v}/\log n$. The log length is at most $(\log n)/7+O(\log\log n)$, so the risk is bounded by
$$
 (1-\delta)^2 B_h(p;[0,1])(\log n)/7+o(\log n).
$$
The low cutoff can be multiplied by any factor $n^{o(1)}\ge1$. In the fixed-family construction take just $L=\log n,U=n/\log n$ in addition to that family. In every case a sufficiently small fixed $\epsilon>0$ gives the hypotheses of the [selective sweep](selective.md), by (2) and the full line slack. The sweep produces $(1-\delta)\alpha n+o(n)$ selected sites in expectation with the stated joint probability bounds.

**Extra directions and lines.** For the arbitrary-direction alternative take $u=1/7,v=0$. If the local bound is $K=n^{2/7+o(1)}$ and the additional single-line list has size $M=n^{10/7+o(1)}$ or smaller, raise $L$ if needed to
$$
 \max\{n^{1/7},\sqrt K,(M/n)^{1/3}\}\log n .
$$
At each site there are at most $K$ extra local lines above the cutoff. Their risk adds $O(K/L^2)=o(1)$ because the entire line mass is $O(1/b)$. For the separate list use the joint estimate on triples. The expected number on lines of that list above the cutoff is $O(M/L^3)=o(n)$, since there are $O(n/b)$ sites on each. Delete one point per offending triple. The lists need not be disjoint.

**Four on a line.** At height $b$ there are $O(b)$ directions and $O(nb)$ lines in each direction meeting the grid. Each has $O(n/b)$ sites. By the joint estimate on quadruples the total expected number of remaining collinear quadruples is
$$
 O\left(\sum_{b>L} b\,(nb)\,(n/b)^4 n^{-4}\right)=O(n/L)=o(n).
$$
Delete one site per such quadruple in all alternatives.

**Simple gap patterns.** In order along a fixed primitive step, the two positive gaps satisfy $r+s\le n/b$. There are $O(nR/b)$ gap pairs with $\min(r,s)\le R$, and likewise with $(r+s)/\gcd(r,s)\le R$. For the latter, group by reduced sum $d\le R$, with at most $d$ coprime positive splits and at most $n/(bd)$ multiples. A starting site has at most $n^2$ choices. Over heights through $U$, multiplying by the joint probability bound gives
$$
 O\left(\sum_{b\le U} b\,n^2(nR/b)\,n^{-3}\right)=O(UR).
$$
Take $R=n^v$. This is $o(n)$, so all these triples can also be removed. The third alternative uses $u=0,v=1/7$, the fourth $u=v=1/14$. A direction with height at most $U$ is determined by two integers of absolute value at most $U$, giving the claimed bound on possible exceptional directions.

Taking a realization of at least the expected net size and then letting the fixed $\delta$ tend to zero proves the assertions, subject to (2).

## 4. Exact verification of the angular bounds

The [enclosure details and commands](angular.md) describe the proof of (2). The largest rational upper bounds in the [record](cover.txt) are
$$
 \frac{144284585418133181}{20615843020800000}<7,\qquad
 \frac{20614938800764001}{6871947673600000}<3 .
$$
The second number still has to be divided by three for the opposite-parity family. There are no sample-based steps in the angular enclosure.
