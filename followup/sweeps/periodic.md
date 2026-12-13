# Reduction of ordered grid sweeps to finite periodic tables

*Proposed analytic result, 13 December 2026. Unrefereed. This note is independent of the numerical certificates.*

An ordering on a grid may depend on the parity of the coordinates or on residues modulo a larger number. Ignoring that dependence can change the leading cost. The result below retains a finite modulus. Both the modulus and the table size may depend on the required accuracy. There is no bound here on the complexity needed to optimize them.

## 1. Two classes with the same supremum

Let $i$ range over $\{0,\ldots,n-1\}^2$, with $x_i=(i+(1/2,1/2))/n$. Allow arbitrary nonnegative masses and arbitrary total orders. Use

$$
 h_i=nm_i,\quad M_n=n^{-2}\sum_i h_i,\qquad
 R_i=\sum_{k<l<i,\ k,l,i\ {\rm collinear}} m_km_l.
$$

Fix a finite $C>0$. Suppose $h_i\le C$, every line has mass at most $2+o(1)$, and $R_i\le (1+o(1))\log n$ at every positive site, uniformly. Take any sequence of grid sizes tending to infinity.

**Claim.** The supremum of $\limsup M_n$ in this class equals the supremum for the following finite tables with the same $C$ and **strict** margins. In fact each subsequential mass limit can be approached from below by such tables, and each strict table works on all sufficiently large grids.

Use a modulus $q$, the residue space $S_q=(\mathbb Z/q)^2$, and primitive normals

$$
 \Omega_q=\{w\in S_q:\gcd(w_1,w_2,q)=1\}.
$$

Use uniform averages, including for $q=1$. A table consists of finitely many layers $f_j(x,r)\ge0$ on the unit square times $S_q$. They are constant on open cells of a common square mesh, with zero boundary values and zero extension. Write $s_j=\sum_{k\le j}f_k$, $f=\sum_j f_j\le C$. Mass means $\mathbb E_r\int f(x,r)\,dx$. For $w\in\Omega_q$ put

$$
 P_{w,z}f(x)=q^{-1}\sum_{r:w\cdot r=z} f(x,r).
$$

There are $q$ terms in this sum. Write $R$ for the Radon transform, integrating in arclength on the line with unit normal $e_\theta=(\cos\theta,\sin\theta)$ and offset $u$ from the origin. Set

$$
 A_f(\theta,u,w,z)=R(P_{w,z}f)(\theta,u),\qquad
 K_q[f](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/6f3ba42d80ff699ed89c235f805bc44698fad0d1/x,r)=\frac3{\pi^2}\mathbb E_{w\in\Omega_q}\int_0^\pi
 A_f(\theta,e_\theta\cdot x,w,w\cdot r)^2\,d\theta .
$$

The two strict tests, with a common positive margin $\epsilon$, are

* For each primitive integer normal $v$ of angle $\theta_v\in[0,\pi)$, every $u,z$, and $w=v\bmod q$, require $A_f(\theta_v,u,w,z)/|v|\le 2-\epsilon$.
* Wherever $f_j(x,r)>0$, require $K_q[s_j](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/6f3ba42d80ff699ed89c235f805bc44698fad0d1/x,r)\le 1-\epsilon$. This includes the whole current layer.

The first test is finite in direction since $A_f\le\sqrt2 C$. The second involves a continuum of pivots and angles. A finite table here means finite data, with no claim about the cost of checking its inequalities.

## 2. The logarithmic line measure

Use all primitive normals with $0<\|v\|_\infty\le n$ and $\theta_v\in[0,\pi)$. The offset $u$ runs over the translated mesh determined by $v\cdot i=l\in\mathbb Z$, of step $\Delta u=1/(n|v|)$. Write $z=l\bmod q$. On these lines use the measure

$$
 \Lambda_n=\frac{\pi^2}{6\log n}\sum_v |v|^{-2}\sum_l
     \Delta u\,\delta_{(\theta_v,u,v\bmod q,l\bmod q)}.
$$

For an array $b$ put $F_n[b]=(|v|/n)\sum_{i:v\cdot i=l} b_i$. For bounded arrays these functions are uniformly bounded because successive sites have spacing $|v|/n$. Only offsets in a fixed compact interval matter. The continuum measure $\Lambda$ is $d\theta\,du$ times the uniform laws of $w\in\Omega_q$ and $z\in\mathbb Z/q$.

We give details of the elementary limits used below.

1. For each fixed $q$, primitive directions weighted by $\pi^2/(6|v|^2\log n)$ converge to $d\theta$ times uniform $w$. In a disk sector of radius $T$ and angle length $\gamma$, the count in a primitive residue $w$ is
   $$
   \frac{\gamma T^2}{2q^2}\sum_{(d,q)=1}\frac{\mu(d)}{d^2}+O_q(T\log(2T)).
   $$
   Indeed insert the Möbius sum for primitivity and count a translated mesh in the sector, with error $O(T/d+1)$ for each $d\le T$. The Euler product and $|\Omega_q|=q^2\prod_{p\mid q}(1-p^{-2})$ give the normalization. Partial summation supplies the logarithm. Replacing the disk by the square adds bounded weight. The discrepancy for angle intervals is $O_q(1/\log n)$ after normalization.
2. The offset mesh for one $z$ has spacing $q\Delta u$. Offset Riemann sums and the first limit give convergence of $\Lambda_n$ on continuous compactly supported tests. Mesh errors tend to zero since $\Delta u\le1/n$.
3. Sample a smooth compactly supported profile $b(x,r)$ inside the square as $b(x_i,i\bmod q)$. On a line, the residues cycle once through $w\cdot r=z$ in $q$ consecutive steps, by primitivity. Line Riemann sums give $F_n[b]=A_b+O_b(q|v|/n)$ uniformly. This error tends to zero in every fixed finite $L^p(\Lambda_n)$, since $|v|/n$ is bounded with weighted mean $O(1/\log n)$. Consequently mixed products of a fixed number of such line functions have the expected integral limit.
4. For functions on a common fixed bounded region, $\|A_b\|_{L^1(\Lambda)}\le\pi\mathbb E_r\|b(\cdot,r)\|_1$. This follows by Fubini. Thus mixed products of uniformly bounded profiles are continuous under $L^1$ approximation. Also $K_q$ is continuous from bounded $L^1$ profiles to $L^1(dx\,d\mathbb P_r)$ on the square. To see this, factor the difference of squares, integrate over $x$ along each line of length at most $\sqrt2$ in the square, and use the same bound.

The exact normalization is useful. For $m_i=h_i/n$, summing over lines gives

$$
 \frac{\sum_i m_i R_i}{n\log n}
 =\frac{1}{\pi^2}\int F_n[h]^3\,d\Lambda_n+o(1). \tag{1}
$$

Each distinct triple occurs six times in the expansion of the cube and is counted once at its last site on the left. Terms with a repetition contribute $O_C(n)$ before division by $n\log n$, since per direction they are bounded by three times the maximum line mass times $\sum_i m_i^2=O_C(1)$, and the maximum line mass is $O_C(1/|v|)$.

**A parity example.** Take height 2 in even columns and 0 in odd columns. The spatial weak limit has density 1, the same as constant height 1 everywhere. For $q=2$ the projected heights before the arclength integral are $2,0$ on the two offset classes for normal residue $(1,0)$, and $1,1$ for each of $(0,1),(1,1)$. The mean cube of the six numbers is 2. Thus the limiting global triple cost is twice that of the constant array. For this example the line Riemann estimate holds directly by interval counts, using the closed unit square for the continuum chord. The chord test is continuous except on a line-parameter set of measure zero, which suffices for integration. This illustrates why mere spatial weak convergence does not determine the cost.

The optional **python residue_checks.py** checks this finite average, counts character multiplicities used in Section 6 for moduli through 32, and checks the distinct-triple identity on small grids. The limits require the proof.

## 3. Why finitely many residue tests suffice

Here is the compactness estimate underlying the reduction. Suppose $|b_i|\le C$ and, for $q=\operatorname{lcm}(1,\ldots,Q)$, the normalized sums $n^{-2}\sum_{i\bmod q=r}b_i\psi(x_i)$ tend to zero for each $r$ and every continuous $\psi$. Then

$$
 \limsup_n\int |F_n[b]|^2\,d\Lambda_n\le \eta_C(Q),
 \qquad \eta_C(Q)\longrightarrow0 . \tag{2}
$$

The bound is uniform over such sequences. The residue variables in the line measure can be omitted for this norm.

For real arrays the off-diagonal part of the squared norm is exactly

$$
 \frac{\pi^2}{6n^4\log n}\sum_{i\ne k} b_i b_k
   \frac{\gcd(|i_1-k_1|,|i_2-k_2|)}{|x_i-x_k|}. \tag{3}
$$

Indeed two sites give one primitive normal of length $|i-k|/\gcd(i-k)$. The diagonal part is $O_C(1/\log n)$. The absolute contribution from $0<|x_i-x_k|\le\delta$ is $O_C(\delta)$ for fixed $\delta>0$ and large $n$. To check it, write $i-k=dv$ with $v$ primitive of either sign. For each $i$ the sum of $\gcd(i-k)/|i-k|$ in this range is at most $\delta n\sum_{0<|v|\le\delta n}|v|^{-2}$.

Cut off the singular factor continuously near the diagonal. The remainder can be approximated uniformly by finite sums $\psi(x_i)\chi(x_k)$, for instance using tensor products of piecewise linear interpolation functions. The positive weights $\gcd(i-k)/(n^4\log n)$ have bounded total mass. In fact replace the gcd by $\sum_{d\le n,\ i\equiv k\bmod d}\varphi(d)$, with $\varphi$ Euler's totient. This is exact off the diagonal. The new diagonal has total weight $O(1/\log n)$. For each $d$ there are $O(n^4/d^2)$ pairs in matching residue classes, proving the bound.

For a separated factor use Cauchy on the residue sums for $b_i\psi(x_i)$ and $b_i\chi(x_i)$. It suffices to control the quadratic form

$$
 \mathcal D_n(a)=\frac1{\log n}\sum_{d\le n}\frac{\varphi(d)}{d^2}
    \sum_{j\in(\mathbb Z/d)^2}|\widehat a(j/d)|^2,\qquad
 \widehat a(\xi)=n^{-2}\sum_i a_i e^{2\pi\mathrm i\,i\cdot\xi}.
$$

This formula is just finite Fourier orthogonality on the two residue coordinates. The frequencies whose least common denominator is at most $Q$ form a fixed finite set, with bounded total weight for fixed $Q$. Their contribution tends to zero by the residue hypothesis.

**Local weight estimate.** For frequencies of denominator greater than $Q$, the limsup of the largest weight of a square of side $1/n$ in the frequency torus is $O(1/Q)$. Count all representations, using weight at most $1/(d\log n)$ per representation. Here are details to account for closely spaced rational points.

Use the ordinary half-open mesh squares in $[0,1)^2$, and a dyadic block $D\le d<2D$. Blocks with $D\ge n/(20Q)$ cost $O(\log(2Q)/\log n)$ altogether, since at most one numerator per $d\le n$ lies in a square. In a smaller block, if the contributing denominators are more than $Q$ apart there are at most $1+D/Q$. Otherwise take a pair $d,d+t$ with $1\le t\le Q$ and numerator difference $k$. For the center $\xi$ of the square, $\alpha=t\xi-k$ satisfies $\|\alpha\|_\infty\le 2D/n$. For every contributing $d'$ with numerator $j'$,

$$
 \|d'\alpha-(tj'-d'k)\|_\infty\le QD/n .
$$

The integer vector is nonzero or $j'/d'=k/t$ would have denominator at most $Q$. Put $\beta=\|\alpha\|_\infty$. Thus $d'\beta\ge 1-QD/n$, and in a coordinate attaining the maximum, $d'\beta$ is within $QD/n$ of a positive integer. There are $O(D\beta)$ possible integers and $O(1+QD/(n\beta))$ choices per integer. This gives $O(QD^2/n)$ denominators. Summing the two bounds over blocks after division by $D\log n$ proves the estimate. Wrapping a square across a coordinate seam changes the bound by an absolute factor.

Finally, for the $n^2$ mesh squares $B$,

$$
 \sum_B\sup_B|\widehat a|^2\ \ll\ n^{-2}\sum_i |a_i|^2 .
$$

On a unit square, the supremum squared is bounded by a constant times the sum of the squared $L^2$ norms of the function and its derivatives in $x,y,xy$. Apply the fundamental theorem of calculus and Cauchy first in one variable and then the other. Rescale each mesh square, sum and apply Parseval. Each derivative costs at most $2\pi n$ and its rescaling gives $1/n$. This proves the displayed inequality.

The high-frequency part of $\mathcal D_n(a)$ therefore costs at most $(O(1/Q)+o_Q(1)) n^{-2}\sum_i|a_i|^2$. For (3) first fix a small cutoff and a sufficiently accurate finite approximation, then take $Q$ large. This proves (2).

**Small layers.** Suppose $b_j\ge0$ are arrays with $\sum_{j=1}^J b_j\le C$ and each has normalized mass at most $C/J+o(1)$. Then

$$
 \lim_{J\to\infty}\limsup_n\sum_j\int F_n[b_j]^2\,d\Lambda_n=0. \tag{4}
$$

The diagonal and the near-diagonal bounds above hold for the sum since $\sum_j b_{j,i} b_{j,k}\le C^2$. Outside the cutoff use positivity and bound the singular factor by $1/\delta$. The sum of the low-frequency contributions to $\mathcal D_n$ is $O_{Q,C}(1/J)+o_{J,Q,C}(1)$ by the squared masses. The high-frequency estimate sums to $O_C(1/Q)+o_Q(1)$ because $\sum_j b_{j,i}^2\le C^2$. Take $J$ large for fixed $\delta,Q$, then $Q$ large, then $\delta$ small.

## 4. From arbitrary ordered arrays to tables

Pass to a subsequence on which $M_n\to M$. The zero case is trivial. Split the order into $J$ consecutive layers of nearly equal mass, with cuts rounded to whole sites. Let $b_j$ be $h$ on layer $j$ and zero elsewhere, and $S_j=\sum_{k\le j}b_k$. Every single site contributes at most $C/n^2$ to $M_n$.

For fixed $J,Q$ use $q=\operatorname{lcm}(1,\ldots,Q)$. Pass to a further subsequence such that for each residue and layer

$$
 \frac{q^2}{n^2}\sum_{i\bmod q=r} b_{j,i}\delta_{x_i}
 \ \longrightarrow\ f_j(x,r)\,dx
$$

weakly. This follows from compactness of bounded positive measures on the square. Since the full residue mesh times $q^2/n^2$ converges to area measure, $f_j\ge0$ and $\sum_j f_j\le C$ almost everywhere. Their total mass is $M$. For the moment these are measurable profiles, with $s_j,f$ defined as in Section 1.

For any fixed primitive normal $v$ and residue $z$, test the line bound against a nonnegative continuous function of the offset and sum over $l\equiv z\bmod q$, dividing by $n$. The left side tends to $q^{-1}\int A_f(\theta_v,u,v\bmod q,z)\psi(u)\,du$. The right side tends to $(2|v|/q)\int\psi$. Thus the first table test holds with bound 2 for almost every offset in each of the countably many directions.

### Transfer of a mixed product

For each layer choose any continuous test $0\le\psi_j(x,r)\le1$ on the square for every residue. Put $d_{j,i}=b_{j,i}\psi_j(x_i,i\bmod q)$. We have

$$
\limsup_n\left|
 \int F_n[d_j] F_n[S_j]^2\,d\Lambda_n
 -\int A_{\psi_j f_j} A_{s_j}^2\,d\Lambda
\right|\le e_C(Q),\qquad e_C(Q)\to0. \tag{5}
$$

To justify the use of (2) with a measurable limiting profile, approximate each of $\psi_j f_j,s_j$ in $L^1$ by smooth profiles supported inside the square with values in $[0,C]$. Sample them on the grid. One can take the approximation index increasing sufficiently slowly with $n$ that both the residue weak limits and the mixed product limits of Section 2 hold for the samples. Explicitly, for approximation index $k$ choose an increasing threshold in $n$ beyond which the error against the first $k$ members of a countable dense family of continuous tests in each residue, and the mixed product error for these smooth profiles, are below $1/k$. Use index $k$ until the next threshold. Section 2 gives convergence of the continuum integrals as $k$ increases. Subtract the sampled arrays from the original ones and apply (2) to each difference. The remaining factors are uniformly bounded in value on a set of bounded line measure. Cauchy and the difference of squares give (5) with an error independent of the tests, $J$, and the profiles.

By Fubini and the residue averages,

$$
 \frac3{\pi^2}\int A_{\psi_j f_j} A_{s_j}^2\,d\Lambda
 =\mathbb E_r\int\psi_j f_j K_q[s_j](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/6f3ba42d80ff699ed89c235f805bc44698fad0d1/x,r)\,dx .
$$

On the grid, $3/\pi^2$ times the line integral with $S_{j-1}$ in place of $S_j$ equals

$$
 \frac{1}{n\log n}\sum_i \frac{d_{j,i}}n
 \sum_{\text{lines through }i}
 \frac12\left(\sum_{k\text{ on the line}}\frac{S_{j-1,k}}n\right)^2 .
$$

The repeated terms cost $o(1)$ after summing over all layers, by the estimate for (1). All remaining pairs are earlier than the pivot. Hence the result is bounded in sum by $\sum_{j,i}d_{j,i}/n^2+o(1)$. Replacing $S_{j-1}$ by $S_j$ costs at most a constant depending on $C$ times the sum in (4), because $F_n[d_j]\le F_n[b_j]$ and $F_n[S_j]+F_n[S_{j-1}]$ is bounded.

Combining these estimates and taking the supremum over the continuous tests gives

$$
 \sum_j\mathbb E_r\int f_j(K_q[s_j]-1)_+\,dx
 \ \le\ \delta_C(J)+\frac3{\pi^2} J e_C(Q), \tag{6}
$$

where $\delta_C(J)\to0$. Continuous tests suffice by regularity of finite measures on the square. In particular we may choose $J$ first, then $Q$, to make this quantity arbitrarily small.

### Obtaining strict margins

Shrink the square about its center by a factor $\sigma<1$ close to one, multiplying the transported densities by $1/\sigma$. This preserves line integrals on corresponding lines and multiplies mass by $\sigma$. Convolve each layer in the plane with the same smooth nonnegative kernel of integral one and sufficiently small support to stay inside the square. The total is bounded by $C/\sigma$. Line integrals are convolved in offset by the projected kernel, so the capacity bound now holds at **every** offset. Shrinking and smoothing approximate the original profiles in $L^1$ as $\sigma\uparrow1$ and the kernel shrinks. Section 2 shows that the left side of (6) changes arbitrarily little for fixed $J,q$. Multiply all profiles by $\sigma$ to restore the bound $C$ and to obtain strict line capacity.

For any small $\tau>0$, multiply layer $j$ by a continuous cutoff which is one where its current through-layer cost is at most $1+\tau$, decreases linearly to zero at $1+2\tau$, and vanishes above that. Compute all cutoffs before applying them. The costs are continuous for the smoothed profiles. The lost mass is bounded by the new left side of (6) divided by $\tau$, and all costs can only decrease. A final multiplication by $1/(1+2\tau)$ yields strict angular margin because costs scale quadratically. Choose $\tau$ small, make (6) small compared with $\tau$ and the desired accuracy, and take sufficiently close approximations throughout. Finally take the infimum of each continuous layer on the closure of each cell of a sufficiently fine common square mesh and set boundary values to zero. Uniform continuity gives arbitrarily small mass loss. All tests persist by pointwise domination. Heights may also be rounded down to rational numbers.

## 5. Realizing a table on large grids

First make the layer label deterministic by increasing the modulus. Choose a large prime $p$ coprime to $q$. For each original residue and cell, leave the total height unchanged. Among the $p$ possible first coordinates modulo $p$ assign the layer labels in proportions approximating $f_j/f$ where $f>0$, using only positive layers. Rounding cumulative proportions to multiples of $1/p$ incurs error at most $1/p$ for each prefix.

Use the Chinese remainder theorem for modulus $pq$. Uniform primitive normals split into independent uniform primitive normals at the two moduli. The total profile is unchanged, so every full line test is unchanged. For a primitive normal modulo $p$ whose second component is nonzero, the first coordinate runs through all $p$ values on each residue line. The projected prefix differs from its old value by at most $C/p$ before arclength integration. The exceptional fraction of normals is $(p-1)/(p^2-1)=1/(p+1)$, with bounded costs. Thus the through-layer costs at **all** points and residues increase by at most $O_C(1/p)$. Take $p$ sufficiently large to retain strict margins. Write $q'$ for the resulting fixed modulus.

At each site sample the total height divided by $n$, and order by assigned layer, breaking ties arbitrarily. Discard zero heights. The total divided by $n$ tends to the table mass by residue Riemann sums. For any line through a site, the projected prefix divided by $|v|$ estimates its through-layer mass with error $O_{\rm table}(1/n)$. Along each cell interval the residue cycle has length $q'$, and the number of intervals is bounded independently of the line. Coincidence with a cell edge is harmless by the boundary convention. This proves the full capacity estimate. Bounding the earlier pairs by half the square of the through-layer mass, the cross and squared errors sum to $O_{\rm table}(1)$ since there are $O(b)$ normals of height $b$.

It remains to sum the main term $A_{s_j}^2/(2|v|^2)$ on the lines through the pivot. For a fixed pivot and residue, in each normal residue the angular function has uniformly bounded variation. At a fixed signed distance along the line the point traces part of a circle as the direction varies, crossing each cell edge only boundedly often. Integrate this variation bound over distances in $[-\sqrt2,\sqrt2]$ and use boundedness to square. The sector estimate in Section 2 now gives $R_i\le K_{q'}[s_j](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/6f3ba42d80ff699ed89c235f805bc44698fad0d1/x_i,i\bmod q')\log n+O_{\rm table}(1)$ uniformly. The margins therefore imply the strict hypotheses of [Prellberg's Theorem 2](https://arxiv.org/pdf/2612.12629v1) for all sufficiently large $n$. This proves the reduction.

## 6. Balance of the total density suffices

Suppose that for every fixed modulus $q$, residue $r$ and continuous spatial test $\psi$,

$$
 n^{-2}\sum_{i\bmod q=r}h_i\psi(x_i)-
 q^{-2}n^{-2}\sum_i h_i\psi(x_i)\longrightarrow0 .
$$

**Corollary.** Then $\limsup M_n\le 1.84$, even when the order depends arbitrarily on residues. No balance condition on any proper prefix is needed.

In (6) the total $f(x,r)$ is now a single density $\rho(x)$ independent of $r$. Keeping just the last layer present at each $x$ might amplify the error in (6) by selecting a tiny fraction of the available mass. Instead retain a fixed fraction at every location.

Fix $0<\delta<1$. At each $x$ of positive density let $j(x)$ be the first layer whose cumulative mass averaged over $r$ reaches $(1-\delta)\rho(x)$. Use a fraction of this layer, the same across residues at that location, to attain equality. The remaining fraction and all later layers form the tail. Denote its portions by $a_l(x,r)\le f_l(x,r)$, and put $a=\sum_l a_l$. Set $j(x)=1$ on the zero set. Thus $\mathbb E_r a(x,r)=\delta\rho(x)$.

Consider single-residue layers $g_j=\rho\,{\bf1}_{j(x)=j}$ and their prefixes $G_j$. A tail pivot $(x,r)$ in layer $l$ has $l\ge j(x)$. Thus

$$
 s_l(y,r')\ge G_{j(x)}(y)-a(y,r')
$$

almost everywhere. Indeed if $j(y)\le j(x)$ then the entire non-tail portion at $y$ has entered by layer $l$. Projected masses are at most $\sqrt2 C$. Taking differences of squares, multiplying by $a_l$ and summing gives

$$
 \delta\sum_j\int g_j(K_1[G_j]-1)_+
 \ \le\ \sum_l\mathbb E_r\int f_l(K_q[s_l]-1)_+
       +\frac{6\sqrt2 C}{\pi^2}\int A_a^2\,d\Lambda. \tag{7}
$$

The deficit on each line is bounded by the projection of $a$. Pairing this with the tail pivot weights gives the integral of the squared projection by Fubini. Null sets in the profiles are immaterial for this integrated argument.

We show $\int A_a^2\,d\Lambda=o_C(\delta)$ uniformly in $q$. At a fixed line put $B(r)=R(a(\cdot,r))(\theta,u)$. Then $0\le B\le\sqrt2 C$ and $\mathbb E B\le\sqrt2 C\delta$ almost everywhere. Write $\widehat B$ for its normalized finite Fourier transform. For primitive $w$, Parseval on the offset residues gives

$$
 \mathbb E_z A_a(\theta,u,w,z)^2=\sum_{k\bmod q}|\widehat B(kw)|^2 .
$$

A frequency of additive order $d\mid q$ is a multiple of uniform primitive $w$ with probability $\varphi(d)/|\Omega_d|=1/(d\prod_{p\mid d}(1+1/p))$. Indeed it is $(q/d)$ times a primitive vector modulo $d$. Reduction of $w$ modulo $d$ is uniform on $\Omega_d$ by prime powers and the Chinese remainder theorem. Exactly $\varphi(d)$ unit multiples of that vector work, with the trivial convention for $d=1$.

For $d\le B_0$ there are at most $\sum_{d\le B_0}d^2$ frequencies and each coefficient has magnitude at most $\sqrt2 C\delta$. The remaining terms after averaging cost at most $\mathbb E B^2/B_0\le 2 C^2\delta/B_0$. Integrating on the bounded line domain gives $O_C(B_0^3\delta^2+\delta/B_0)$. Take $B_0=\lfloor\delta^{-1/4}\rfloor$.

Choose $\delta$ small, then $J$ and $Q$ large enough in (6) that the first term on the right of (7) is arbitrarily small compared with $\delta$. We obtain single-residue profiles with arbitrarily small weighted excess and the same total $\rho$. They inherit its line capacities. Apply the smoothing and trimming argument of Section 4 with modulus one.

Such strict single-residue tables give continuous ordered sweeps of the same mass. In each cell distribute the constant full density among vertical stripes. Use $N$ equal periods within the cell, dividing each period in the exact layer proportions. Order by layer and then by first coordinate, for example with clock $2j+x_1$ on layer $j$. This is atomless. Full line loads are unchanged. On a line whose unit tangent has first component of magnitude at least $\gamma>0$, the through-layer chord differs from the fractional through-layer chord by $O_{\rm table}(1/(N\gamma))$, since only the two incomplete periods per cell matter. The exceptional angles have measure $O(\gamma)$ with bounded loads. Taking $\gamma=N^{-1/2}$ gives uniform convergence of the through-layer angular costs. Earlier loads are no larger. Apply [the 1.84 bound](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/6f3ba42d80ff699ed89c235f805bc44698fad0d1/overlap.md) and let the approximation loss tend to zero.

Thus beating 1.84 in the discrete ordered model requires a persistent spatial bias in total mass at some fixed modulus along a subsequence. The reduction itself permits arbitrary residue dependence. Neither result imposes a new upper bound on unrestricted no-three-in-line sets.
