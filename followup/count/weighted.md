# A weighted entropy bound on all no-three-in-line subsets

*14 December 2026. Mathematical draft and computation by OpenAI Codex in a user-directed investigation. Unrefereed. This note is outside Lean.*

**Proposed bounds.** For all sufficiently large $n$,

* the number of no-three-in-line subsets of the full $n\times n$ square, summed over **all** sizes, is at most $n^{1.09n}$,
* on either fixed checkerboard colour, the corresponding total is at most $n^{0.80n}$,
* for subsets of the full grid of size at most $n$ the total is at most $n^{0.80n}$.

In the third case a [lower estimate](README.md) exceeds $n^{0.72589n}$ even at size exactly $n$. All three estimates concern ordinary integer collinearity. The first bounds the number of saturated sets and allows that number to be positive.

This note builds on the [random-prefix argument](upper.md), retaining the distribution of the conditional probabilities instead of tracking just their entropy. We give an integral bound with a free positive polynomial and a rational certificate for each comparison. A [Lean proof](lean/README.md) establishes a separate, more conservative power saving from the integer determinant condition.

## 1. A bound from a polynomial

Write $a_d(n,m)$ as in [the companion proof](upper.md), with $d=1$ for the whole board and $d=2$ for a single colour. Fix $c>0$, $K=39d/25$, and a strictly positive polynomial $g(t,s)$ on the unit square. Put
$$
 \begin{aligned}
 f(t,s)&=(1-t)\int_0^s g(t,r)\,dr,\\
 A(t,s)&=1-g(t,s)+(1-t)g_t(t,s),\\
 B(t,s)&=\int_0^s A(t,r)\,dr=s+f_t(t,s),\\
 H(t,s)&=g(t,s) A(t,s)-\tfrac13 g_s(t,s) B(t,s).
 \end{aligned}
$$
Subscripts denote differentiation. Write $x_+=\max(x,0)$. We prove
$$
 \limsup_{n\to\infty}\frac{\log\big(\sum_{0\le m\le cn}a_d(n,m)\big)}{n\log n}
 \le c f(0,1)+\frac{2}{3\sqrt{3K}}\int_0^1\!\!\int_0^1
 \frac{H(t,s)_+^{3/2}}{g(t,s)^2}\,ds\,\frac{dt}{\sqrt{t(1-t)}} . \tag{1}
$$
The proof only needs $K$ up to the certified projection coefficient of [§5 of the companion proof](upper.md#5-the-two-tests).

### Conditional probabilities and an information potential

Use a uniformly ordered, uniformly random member of any nonempty family of legal $m$-sets. Write $L=\log n$, $p_j$ for the random conditional law of the next site given the prefix of length $j$, and $I_j$ for the mutual information of the next two sites given this prefix, averaged over it. Thus
$$
 I_j=\mathbb E H_{\rm Sh}(p_j)-\mathbb E H_{\rm Sh}(p_{j+1}),\quad
 \sum_{j=0}^{m-2} I_j\le 2L .
$$
Define $s(p)=-\log(np)/L$ for $p>0$. Write $\langle q\rangle_j=\mathbb E\sum_x p_j(x)q(s(p_j(x)))$, omitting zero terms. Denote the identity function of $s$ by $\mathrm{id}$ and let $\sigma(s)=\min(1,\max(0,s))$. The following bounds control the endpoints:
$$
 \langle (s-1)_+\rangle_j\le1/(\exp(1)L),\qquad
 \langle (-s)_+\rangle_j\le \frac{\log^+(n/(m-j))}{L}. \tag{2}
$$
The first follows by maximizing $p\log(1/(n^2p))$ on $0<p<1/n^2$. The second uses $p_j(x)\le1/(m-j)$, since the remaining set has a uniform permutation. In particular the sum over $j$ of the two bounds is $O(n/L)$ by the factorial estimate.

Extend $f$ in $s$ by its tangent at either endpoint. It is increasing for $t<1$, and $f(1,s)=0$. For $t\in[0,1]$ define $M_j(t)=\langle f(t,\cdot)\rangle_j$. For large $L$ the function
$$
 \Phi_t(p)=p f(t,s(p)),\qquad \Phi_t(0)=0
$$
is concave on $[0,1]$. Indeed $\Phi_t''(p)=(f_{ss}/L-f_s)/(pL)$ on each smooth piece, with matching first derivatives at the joins. Here $g$ has a positive minimum and bounded derivative.

When another point is exposed, the conditional expectation of each new probability equals the old probability by exchangeability. Thus $M_j(t)-M_{j+1}(t)\ge0$. Whenever an exposure drives a probability $p>0$ to zero, its contribution to the expected gap between the tangent and the function is exactly
$$
 \Phi_t(p)-p\Phi_t'(p)=p f_s(t,s(p))/L.
$$
As in [(2) of the companion proof](upper.md#1-entropy-and-forbidden-pairs), for two independent draws $x,y$ from the current marginal, the events that they are distinct and collinear with a given prefix site are disjoint across prefix sites. The true conditional law of $x$ upon seeing $y$ assigns zero to such $x$. We may therefore count these events with the extra factor $f_s(t,s(p_j(x)))/L$.

## 2. The weighted collision estimate

We prove the following inequality for $1\le j\le m-2$. Restrict $t$ to any fixed compact subinterval of $(0,1)$ and let $h(t,a)$ be any continuous nonnegative function there for $0\le a\le1$. Put $J(t,v)=\int_0^v h(t,a)^2\,da$. Then
$$
 M_j(t)-M_{j+1}(t)\ \ge\
 \frac{Kj}{n^2}\left[
 3\left\langle f_s(t,s)^{1/3}J(t,\sigma(s))\right\rangle_{j-1}
 -2\int_0^1 h(t,a)^3\,da\right]-e_j, \tag{3}
$$
where the errors are uniform in $t$, with $\sum_j e_j=o(1)$.

Fix the prefix $Q$ of length $j-1$. Use $p,p_r,D_Q$ as in [§2 of the companion proof](upper.md#2-removing-the-last-exposed-site). Here $r$ denotes the next exposed site. Call a distinct pair bad if $p_r(x)/p(x)$ lies outside $[1-\eta,1+\eta]$, with $\eta=1/L$. This relation is symmetric on the support by the pair law. The ordered bad-pair mass is at most $4D_Q/\eta^2$, since $\psi(u)=u\log u-u+1$ is at least $\eta^2/4$ outside that interval for large $L$.

Use the same primitive directions with $L^6\le b\le n$, mesh parameter $z=e/(n(a+b))$, and light sites with $p(x)\le\eta/(2nb)$. Write
$$
 \mu_x=p(x)f_s(t,s(p(x)))^{1/3}.
$$
On a line of a retained direction, keep distinct ordered triples $(r,x,y)$ of light sites with **all three pairs good**. The weighted product for that triple before division by $L$ is
$$
 p(r)\,p_r(x)\,p_r(y)\, f_s(t,s(p_r(x))).
$$
This is at least $(1-O(\eta))p(r)p(x)p(y) f_s(t,s(p(x)))$ by the good-pair property and uniform Lipschitz and positivity bounds on $f_s$. The restriction is invariant under every permutation of the three sites. Averaging over permutations and using the arithmetic-geometric mean inequality lower-bounds the sum by $(1-O(\eta))$ times the sum of $\mu_r\mu_x\mu_y$ over those triples.

Let $M$ be the line's light $\mu$-mass and $B_\ell$ the ordered bad-pair mass on those sites with weights $p$. Before removing repeats and bad pairs the cube is $M^3$. The two losses are at most $C\eta z M^2$ and $C B_\ell M$, respectively. For any $0\le u\le C'z$ multiply the lower bound by $\lambda^2$ where $\lambda=\min(1,2u/M)$ if $M>0$. This is valid since the retained sum is nonnegative. Using $\lambda M\le2u$ and $\lambda^2 M^3\ge3u^2 M-2u^3$, the retained sum is at least
$$
 3u^2 M-2u^3-O(\eta z^2 M)-O(z B_\ell).
$$
For $M=0$ it holds directly. Summed over lines, the two errors are $O(\eta L/n^2+D_Q/(n L^4))$ as in the unweighted argument.

Denote the angular polynomial in [§3 of the companion proof](upper.md#3-projections-at-the-entropy-scale) by $g^{\rm ang}_s$ to distinguish it from the present polynomial. Use the certified bounds $P_0$ and $G$ there, taking a positive **upper** bound for the integral $G$. Use the line test
$$
 u=z\,\frac{P_0}{G}h(t,\log b/L)
   \sqrt{(g^{\rm ang}_{a/(a+b)}(w_\ell))_+}.
$$
The mesh sums (5)–(7) there also allow continuous height factors $h^2,h^3$. To see this, approximate uniformly by functions constant on finitely many intervals in $\log b/L$ with coefficients depending on $t$. On each interval subtract (5) at the endpoints, intersecting with the allowed heights for a light site in the linear term. The total normalized error of a uniform approximation is bounded by a constant times its supremum error.

For site $x$ the light condition cuts off the logarithmic height at $\sigma(s(p(x)))+O(\log L/L)$, also allowing for the discarded bottom interval. Thus the linear term uses $J(t,\sigma(s(p(x))))$. The cubic term uses all heights. Multiplying by $j/L$ by prefix symmetry, averaging over $Q$, and taking the geometric coefficient $24dP_0^3/(\pi^2G^2)$ gives (3). One may reduce this coefficient to $K$ since the left side is nonnegative even when the bracket is negative. All errors are $o(j/n^2)+O(jI_{j-1}/(nL^5))$, which sum to $o(1)$.

## 3. Choosing the test and summing

Put $t_j=j/(cn)$ and $\ell=\max(0,m-\lceil n/L\rceil)$. We stop the sum at $\ell$ positions, keeping the original conditional laws of the $m$-set. Omitting the last at most $\lceil n/L\rceil$ positions from the normalized upper bound costs $O(1/L)$ since $\langle\mathrm{id}\rangle_j\le1$. When $\ell<2$ the bound follows immediately, so suppose $\ell\ge2$.

On $\delta\le t\le1-\delta$, with fixed $0<\delta<1/2$, choose
$$
 h(t,a)^2=\frac{1}{3Kc^2t}
 \left(\frac{\partial}{\partial a}\frac{B(t,a)}{f_s(t,a)^{1/3}}\right)_+ .
$$
This is continuous. Since $B(t,0)=0$, for $0\le s\le1$ we get
$$
 3Kc^2 t f_s(t,s)^{1/3}J(t,s)\ge B(t,s)=s+f_t(t,s).
$$
Take $h=0$ outside the indicated times, where we only use concavity. Summing (3) over $1\le j\le \ell-2$ gives
$$
 \sum_{j=0}^{\ell-2}\big(M_j(t_j)-M_{j+1}(t_j)\big)
 \ge \frac1{cn}\sum_{j=0}^{\ell-1}\langle s+f_t(t_j,s)\rangle_j
   -2Kc^2\int_\delta^{1-\delta} t\int_0^1 h(t,a)^3\,da\,dt-O(\delta)-o(1).
$$
For clarity, the linear term in (3) first gives the expectation at $j-1$. Shift the summation index and replace the time by its neighbour at cost $o(1)$ after normalization. Use (2) to remove $\sigma$ in $s+f_t$. All omitted time slices together cost $O(\delta)+o(1)$ there, since $f_t$ is Lipschitz in $s$ uniformly on the full time interval. For the nonnegative cubic cost, extending the Riemann sum to all times in $[\delta,1-\delta]$ is an upper bound, even if $m<cn$.

Telescoping the left side and varying $t$ by steps of $1/(cn)$ gives
$$
 M_0(0)-M_{\ell-1}(t_{\ell-1})
   +\frac1{cn}\sum_{j=0}^{\ell-1}\langle f_t(t_j,s)\rangle_j+o(1).
$$
Taylor's error is uniform after averaging by (2), since the second time derivative grows at most linearly in $|s|$. We have $M_0(0)\le f(0,1)+O(1/L)$. At the terminal index $s\ge -\log L/L$ by $p_{\ell-1}(x)\le1/(m-\ell+1)$, so $M_{\ell-1}(t_{\ell-1})\ge-o(1)$.

Cancel the time-derivative sums. The chain rule for a uniform family and $\log(m!)=mL+O(n)$ express the normalized log-count as $\sum_j\langle\mathrm{id}\rangle_j/n+O(1/L)$. Finally,
$$
 \partial_s(B/f_s^{1/3})=\frac{H}{(1-t)^{1/3}g^{4/3}}.
$$
First let $n$ tend to infinity, then let $\delta$ decrease to zero. Substituting the derivative, multiplying by $c$ and using integrability at both endpoints gives (1) for each size uniformly. Summing at most $2n+1$ nonzero counts does not change the bound.

## 4. Rational integral certificates

Run in this folder with Python 3.10+ and the standard library

~~~sh
python -B -S weighted.py
~~~

[The program](weighted.py) first checks the angular potential from [the original count bound](potential.py). It then reads three tables. Each first line gives the two degrees $(14,8)$ and the common denominator $D=10^8$. In row $i$ and column $j$ counting from zero, the integer is $D$ times the coefficient of $P_i(2t-1)P_j(2s-1)$ in $g$, where $P_i$ is the Legendre polynomial with $P_i(1)=1$. The search used floating-point minimization of a quadrature approximation to (1). The rounded tables alone are inputs to verification.

| Input | $c$ | $K$ | $cf(0,1)$ | Right side of (1) below |
|---|---:|---:|---:|---:|
| [Full square](v2.dat) | 2 | 1.56 | 0.37734922 | 1.087 |
| [At most $n$ points](v1.dat) | 1 | 1.56 | 0.47857658 | 0.796 |
| [Either colour](vc.dat) | 1.577 | 3.12 | 0.26471466805 | 0.798 |

The first and third cutoffs include all sizes, using the row bound and [the four-direction upper bound](../checkerboard/lean/README.md) respectively. The stated exponents have strict room for the asymptotic errors.

For the integration in (1), split at $t=1/2$ and use the two substitutions
$$
 t=x^2/2,\qquad t=1-x^2/2,\qquad 0\le x\le1.
$$
Each part of the integral becomes twice a uniform integral on the square of
$$
 F(H,Y)=\sqrt{H_+^3/Y},\qquad Y=(2-x^2)g^4 .
$$
This function is convex for $Y>0$, being the perspective $Y(H/Y)_+^{3/2}$ of a convex function. Both arguments are polynomials of bidegree at most $(114,32)$ after either substitution.

Convert both to the tensor Bernstein basis of that bidegree and subdivide both variables four times by the midpoint de Casteljau algorithm. All controls for $Y$ are checked positive. Hence $g$ is nowhere zero, and the positive value at the origin verifies its sign. On each rectangle the basis functions are nonnegative and sum to one, with equal integral averages. By Jensen's inequality, the average of $F$ is bounded by the arithmetic mean of $F$ on the paired controls. The two charts together give $2\cdot16^2\cdot115\cdot33=1{,}943{,}040$ control pairs per test. The basis conversion, subdivision, sign checks and upper rounding of square roots are all done with integers. The term $cf(0,1)$ uses the integral of the Legendre basis, leaving only column zero.

These checks verify the inputs and integral inequalities. They do not formally verify the probability argument.
