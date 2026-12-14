# From arbitrarily ordered arrays to terminal tests

*Proposed analytic transfer, 14 December 2026. Unrefereed. This note gives a direct argument with linear angular tests. It uses the local frequency estimate in [Section 3 of the periodic reduction](../../../periodic.md#3-why-finitely-many-residue-tests-suffice).*

## Statement

For each $n$ give the sites $i\in\{0,\ldots,n-1\}^2$ masses $m_i=h_i/n$ with $0\le h_i\le C_0$ for a fixed finite $C_0$, and put $x_i=(i+(1/2,1/2))/n$. Let $M_n=\sum_i m_i/n$. Order the sites arbitrarily. Assume

* the line masses on rows, columns and diagonals of slopes $\pm1$ are at most $2+o(1)$ uniformly,
* at every positive pivot $i$ the sum $R_i$ of $m_jm_k$ over unordered earlier pairs collinear with $i$, in all directions, is at most $(1+o(1))\log n$ uniformly.

Take any subsequence on which, for every fixed modulus $q$ and residue pair $r$,
$$
 n^{-2}\sum_{i\bmod q=r}h_i\,\delta_{x_i}
       \ \rightharpoonup\ q^{-2} f(x)\,dx . \tag{1}
$$
Suppose $f\,dx$ has the eight square symmetries. Then the limit of $M_n$ satisfies the [same upper bound](README.md#what-is-bounded) as the continuum problem. In particular a fixed bounded Riemann-integrable square-symmetric density sampled on the grid satisfies (1), by Riemann sums. The orders may vary with $n$ and can use all the residues. If every subsequential limit of the full spatial measures is symmetric and every fixed residue imbalance vanishes, compactness gives the limsup version.

The limit has density bounded by $C_0$, and its four marginal densities are at most 2. Indeed the projected unnormalized measures $n^{-2}\sum h_i\delta_{x_i}$ use a mesh of step $1/n$ for each of the four linear forms and mass at most $(2+o(1))/n$ per level. Test with continuous nonnegative functions. No assumptions are made on the order of the mass at a fixed macroscopic location.

All we need is the existence of terminal pivots satisfying (1) of the continuum note for the square and the core. Below $U$ is either region in physical coordinates. Its boundary has area zero. Put $a_i=h_i{\bf1}_{x_i\in U}$ and $\rho=f{\bf1}_U$. The convergence in (1) still holds with $a,\rho$ in place of $h,f$.

## Linear angular tests

Use the same $t,v,g$ as in the continuum note. For a Euclidean unit vector $e$ put $\psi(e)=g(t(e))/\|e\|_\infty$. This is even and
$\int_0^\pi\psi(e_\theta)^2\,d\theta=\int_0^4 g^2\,dt$. For any bounded array $b$ set
$$
 L_n(b;i)=\frac{\pi^2}{6n^2\log n}\sum_{j\ne i}
 b_j\gcd(i-j)\frac{\psi(e_{ij})}{|x_i-x_j|_2},\qquad
 e_{ij}=\frac{x_i-x_j}{|x_i-x_j|_2}.
$$
The gcd of two coordinates is taken on their absolute values. Denote the sum of $b_j/n$ on the line through $i$ with primitive direction $v$, excluding $i$, by $B_v$. Then
$$
 L_n(b;i)=\frac{\pi^2}{6\log n}\sum_v\frac{\psi(v/|v|_2)}{|v|_2}B_v,
$$
using one sign per primitive direction and $\|v\|_\infty\le n$. For the array supported on the earlier part of $a$ at a positive pivot,
$$
 \sum_v B_v^2\le 2R_i+\sum_j(h_j/n)^2\le 2R_i+C_0^2.
$$
By the primitive-direction sum in [Section 2](../../../periodic.md#2-the-logarithmic-line-measure), or Möbius inversion in sectors followed by partial summation,
$$
 \frac{\pi^2}{6\log n}\sum_v |v|_2^{-2}\psi(v/|v|_2)^2\ \longrightarrow\ \|g\|_2^2 .
$$
Cauchy gives the uniform upper estimate $\pi\|g\|_2/\sqrt3+o(1)$ for this earlier part.

We use two estimates. The symbol $E_n$ means the uniform average $n^{-2}\sum_i$.
$$
 E_n\big|L_n(a;i)-L(\rho;x_i)\big|\longrightarrow0,\qquad
 L(\rho;x)=\int\frac{g(t(x-y))}{\|x-y\|_\infty}\rho(y)\,dy. \tag{2}
$$
For $0\le b_i\le C_0$ with $E_n b\to\epsilon$,
$$
 \limsup_n E_n b_i L_n(b;i)=o_{C_0,g}(\epsilon)
       \quad\hbox{as }\epsilon\downarrow0 , \tag{3}
$$
uniformly over such sequences. In (3) the displayed equality means an upper bound by a nonnegative function which is little-oh of $\epsilon$. The explicit kernel in (2) is continuous as a potential of a bounded density, by cutting out a small ball with uniformly small integral.

## Proof of the two estimates

For real or complex arrays put
$$
 \mathcal D_n(b)=\frac1{\log n}\sum_{d\le n}\frac{\varphi(d)}{d^2}
 \sum_{j\in(\mathbb Z/d)^2}|\widehat b(j/d)|^2,\qquad
 \widehat b(\xi)=E_n b_i\exp(2\pi\mathrm i\,i\cdot\xi).
$$
Here $\varphi$ is Euler's totient. By orthogonality this is the nonnegative quadratic form with matrix weights
$$
 \frac1{n^4\log n}\sum_{d\le n,\ i\equiv k\bmod d}\varphi(d).
$$
Off the diagonal the sum over $d$ equals $\gcd(i-k)$. For uniformly bounded arrays the diagonal contributes $O(1/\log n)$.

We record the quantitative input. The contribution of frequencies of least common denominator greater than $Q$ is at most
$$
 \big(O(1/Q)+o_Q(1)\big)\,E_n|b_i|^2 . \tag{4}
$$
Indeed each frequency square of side $1/n$ carries that much weight by the [local weight estimate](../../../periodic.md#3-why-finitely-many-residue-tests-suffice), counting different representations. The sum of the squared suprema of $\widehat b$ over these squares is $O(E_n|b_i|^2)$ by the rescaled two-variable Sobolev estimate proved there. These estimates do not require (1). Each fixed frequency has bounded total weight since $\sum_{d\le n}\varphi(d)/d^2=O(\log n)$. There are $O(Q^3)$ frequencies of denominator at most $Q$.

For (2) it suffices to pair the difference against any $|c_i|\le1$, including its sign. Terms with $0<|x_i-x_j|_2\le\delta$ contribute $O_{C_0,g}(\delta)$ uniformly at each pivot. Indeed write $i-j=t v$ with $t>0$ and a signed primitive $v$, then sum at most $\delta n/|v|_2$ terms per direction, each with $\gcd(i-j)/|x_i-x_j|_2=n/|v|_2$. The continuum has the same local bound by polar integration.

Cut off continuously around the diagonal and approximate the remaining continuous kernel uniformly by finite sums of products $u(x)w(y)$. The total mass of the arithmetic weights is bounded, either by counting congruent pairs or by (4) with $Q=1$. For any product, the nonzero frequency terms pair $c_i u(x_i)$ with $a_i w(x_i)$. The second factor has every fixed nonzero rational Fourier coefficient tending to zero by (1). Its nonzero-frequency quadratic contribution therefore tends to zero by (4), first fixing $Q$ and then increasing it. Cauchy controls the mixed term since the first factor has uniformly bounded total quadratic form. The zero frequency carries weight tending to $6/\pi^2$, cancelling the prefactor in $L_n$. For example, expand $\varphi(d)/d=\sum_{s\mid d}\mu(s)/s$ and use the harmonic sum. The other zero-frequency factor $E_n a_i w(x_i)$ tends to $\int\rho w$. This proves (2) by removing the approximation and cutoff.

For (3) the same short-distance estimate contributes $O_{C_0,g}(\delta\epsilon)$ after the outer average. At distances at least $\delta$, positivity bounds the rest by $O_g(\mathcal D_n(b)/\delta)$. The low-frequency coefficients have absolute value at most $E_n b$, and (4) applies with $E_n b_i^2\le C_0 E_n b$. Thus the limsup is bounded by a constant times
$$
 \delta\epsilon+\delta^{-1}(Q^3\epsilon^2+\epsilon/Q).
$$
Take $Q=\lfloor\epsilon^{-1/4}\rfloor$ and $\delta=\epsilon^{1/8}$. This proves (3), with **no residue condition on the tail**.

## Choosing one pivot for all necessary tests

Fix $U$ of positive limiting mass. Take the last positive sites of $a$ in the given order up to normalized mass $\epsilon+O(C_0/n^2)$, for $0<\epsilon<\int\rho$. Write $b$ for the restriction to this tail. At each of its pivots the earlier array contains all of $a-b$. Thus the excess of $L(\rho;x_i)$ over the angular bound is at most
$$
 |L(\rho;x_i)-L_n(a;i)|+L_n(b;i)+o(1).
$$
With probabilities proportional to $b_i$, the first term tends to zero for fixed $\epsilon$ by (2), and the limsup of the second tends to zero with $\epsilon$ by (3). The same is true for the sum over any fixed finite list of nonnegative tests. Choose one pivot satisfying these estimates in sum by averaging. Send $\epsilon$ to zero along a sequence, choosing sufficiently large $n$ each time, and take a convergent subsequence of pivots. It lies in the closed region $U$. By continuity its potential satisfies the angular inequality for the whole list. Taking all tests from the certificate and their eight transforms suffices. Alternatively a countable dense family followed by uniform approximation gives simultaneous validity for every continuous nonnegative test.

Transform back to the normalized square. By symmetry this is precisely the inequality required in [the two-pivot proof](README.md#two-terminal-pivots), since the scale change multiplies the kernel by 2 and the unit probability measure divides by $M$. Only membership of the second pivot in the closed core was used. This completes the discrete transfer.
