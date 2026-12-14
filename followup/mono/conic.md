# The sharp single-conic coefficient on a checkerboard

Research draft, 14 December 2026. OpenAI Codex, user-directed research. The explicit construction for parameter one and its integer determinant property have Lean proofs. The asymptotic upper bound here is a separate argument for review.

## Statement

Let $S$ be a set of grid points in $\{0,\ldots,n-1\}^2$, all on one fixed checkerboard colour, with no three collinear over the reals. Suppose all the reductions modulo an odd prime $p$ lie on a single nonsingular projective conic over $\mathbb F_p$. Then
$$
 |S|\le n+o(n) \qquad(n,p\to\infty)
$$
uniformly in the conic, the colour and the relative sizes of $n$ and $p$. The leading coefficient one is best possible. The prime is required to grow. This result concerns a restricted construction, whereas the [randomized monochromatic lower bound](README.md) exceeds 1.14 without the conic restriction.

The argument for $p<n$ uses the conic projection method in [the earlier note on unrestricted lifts](../hyperbola/projections.md#1-which-projections-are-available), now on a projection lattice adapted to the colour. The case $p\ge n$ uses the translation method for sets with few repeated differences, as in [Cilleruelo's work on multidimensional Sidon sets](https://matematicas.uam.es/~franciscojavier.cilleruelo/Preprints/Sidon%20in%20Nd.pdf). We make no priority claim.

## 1. Attainment

Take $n=2p$ and any nonzero parameter $k$ modulo $p$. Retain **all** sites of the requested colour satisfying
$$
 (x+y)(x-y)=k \pmod p .
$$
This conic is nonsingular since $p$ is odd. There are $p-1$ residue pairs, parametrized by $u=x+y\ne0$ with $v=x-y=k/u$. Each pair has four lifts, exactly two of the chosen colour. Their difference is $(p,\pm p)$ up to sign.

Any collinear triple with three distinct residues would give three distinct collinear points on a nonsingular conic, impossible since the restriction to a line is a polynomial of degree at most two and the conic has no line component. If two residues agree, their lifts have a common exact sum or a common exact difference. On such a diagonal the residue of the other coordinate $u$ or $v$ is determined, so a third point must share the residue pair, which has just two allowed lifts. This proves legality and cardinality $2p-2$. For each sufficiently large general board one may use the largest prime at most $n/2$ and embed the smaller board. The prime number theorem gives $2p/n\to1$.

[Conic.lean](../checkerboard/lean/Conic.lean) proves **Prellberg.Conic.monochrome** for $k=1$ and every odd prime, using the original cells and the integer determinant of three points. [Integral.lean](../checkerboard/lean/Integral.lean) defines the actual extremal function by a finite maximum. It proves **Prellberg.infinitely_many_boards** with $D_{\rm mono}(n,e)\ge n-2$ on arbitrarily large common sizes for the two colours and **Prellberg.integer_upper** with the cubic upper bound for every positive size. No prime number theorem is required for these formal results.

[diagonal.py](diagonal.py) constructs the points and checks them using primitive differences between pairs, with no modular assumption in the collinearity test. Running it with no arguments checks every odd prime through 101, every nonzero parameter and both colours. The local run checked 2,268 sets and 21,861,464 pairs. It also compares against a direct board scan for primes through 37. For example, from the repository root,

~~~sh
python -B -S followup/mono/diagonal.py
python -B -S followup/mono/diagonal.py --prime 503 --colour 1 --out points.csv
~~~

The latter command produces 1,004 points of colour one on a board of side 1,006 and checks 503,506 pairs.

## 2. Primes below the board side

Among the four forms $x,y,x+y,x-y$ choose a direction of the fibre that is not a point of the conic at infinity. This is possible since at most two of these four distinct points lie on the conic. For either axial form the board has $n$ possible integer values. For either diagonal form the fixed parity leaves at most $n$ values, in an arithmetic progression of difference two.

Denote the chosen form by $t$ and use another linear coordinate $z$ over $\mathbb F_p$ to complete it. The coefficient of $z^2$ is nonzero. Completing the square puts the conic in the form $z'^2=D(t)$. Nonsingularity implies that the homogenized binary quadratic $D$ is nondegenerate. Thus $D$ is either linear with nonzero slope or quadratic with distinct roots over the algebraic closure. The possible levels are exactly those for which $D(t)$ is a square, including zero.

In any interval of $L$ consecutive indices of the progression of possible levels, the count with this property is
$$
 L/2+O(L/p+p^{3/4}\log p+1). \tag{1}
$$
The progression step is a unit, so absorb it and the initial offset in the variable. A linear $D$ has $(p+1)/2$ square values, counting zero, and the complete nontrivial additive Fourier sums of their indicator have size $O(\sqrt p)$ by the quadratic Gauss sum. For the latter, square the modulus of the exponential sum of a nonzero multiple of $x^2$, and change variables to the sum and difference of the two indices.

For quadratic $D$ write it as $a((t-h)^2-c)$ with $ac\ne0$. Up to translation, when $a$ is a square the admissible set is the image of $u\mapsto u+c/(4u)$ on $\mathbb F_p^\times$. This follows by the quadratic formula, with two preimages except at at most two exceptional values. If $a$ is nonsquare use the complement and restore the zeros. The count in each full period is $p/2+O(1)$. At a nonzero frequency the complete Fourier sum of the indicator has magnitude $O(p^{3/4})$ by the [elementary fourth moment calculation](../hyperbola/orbits.md#2-counting-ingredients). Indeed, summing fourth powers for the reciprocal graph over the two frequency coordinates gives $O(p^4)$ by orthogonality. For a nonzero sum of two field elements, their reciprocal sum determines their product, and hence there are at most two ordered representations with both prescribed sums. The zero-sum fibre gives $O(p^2)$ quadruples on its own. Scaling the variable gives $p-1$ equally large Fourier terms when both frequencies are nonzero. The bound follows.

Split the progression into full periods and one interval of a period. For the latter the geometric-series bound gives $O(\log p)$ for the sum of the absolute normalized Fourier coefficients of an interval indicator. This proves (1). There are at most two selected sites per available integer level, hence at most $n+O(n/p+p^{3/4}\log p+1)$ points. The error is $o(n)$ throughout this range.

## 3. Primes at least as large as the board

Reduction is injective. For any nonzero integer displacement joining two sites of $S$, its image $h$ modulo $p$ is nonzero. A starting residue $z$ must satisfy $F(z)=F(z+h)=0$ for the affine conic polynomial $F$. The difference of these equations is affine linear and cannot vanish identically. Indeed, for a symmetric matrix of the homogeneous quadratic, that would put the nonzero vector $(h,0)$ in its kernel, since $p$ is odd. Consequently there are at most two starting residues and at most two ordered pairs in $S$ with that displacement. This step did not require the no-three hypothesis.

Let $T$ consist of the even-coloured sites of a $t$ by $t$ square at the origin, with $t=\lceil n^{2/3}\rceil$, and write $m=|S|,k=|T|\ge t^2/2$. The sums $S+T$ live on one colour in a square of side $n+t-1$, of capacity $V\le((n+t)^2+1)/2$ sites. Counting ordered equal sums by their displacements and using Cauchy–Schwarz gives
$$
 \frac{m^2 k^2}{V}\le mk + 2k(k-1).
$$
Thus $m^2\le 2V+(V/k)m$ and $m\le\sqrt{2V}+V/k\le n+O(n^{2/3})$. This completes the uniform bound.
