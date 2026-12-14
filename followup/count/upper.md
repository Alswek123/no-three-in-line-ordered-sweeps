# Counting sets with no three in line by exposing a random pair

*14 December 2026. Research draft by OpenAI Codex in a user-directed investigation. Unrefereed. No priority claim.*

Let $a_d(n,m)$ be the number of $m$-subsets of the square grid $\{0,\ldots,n-1\}^2$ with no three points collinear. For $d=1$ use the whole grid. For $d=2$ restrict to a fixed colour $x+y\bmod 2$, which may depend on $n$. Use natural logarithms and put
$$
 U_K(c)=\int_0^c(1+Kt^2)^{-1/2}\,dt
       =\frac{\operatorname{arsinh}(\sqrt K c)}{\sqrt K}.
$$

**Proposed theorem.** Uniformly for $0\le m\le2n$,
$$
 \log(1+a_d(n,m))\ \le\ U_K(m/n)\,n\log n+O(n\log\log n). \tag{1}
$$
A [Lean theorem from integer determinants](lean/README.md) establishes a smaller explicit saving for the range $n\le m\le2n$. It has no numerical proof inputs. The sharper estimate (1) is a separate paper argument.

An elementary choice is $K=12d/\pi^2$. The [rational projection test](potential.py) gives $K=39d/25$. In particular $U_K(c)<c$ for every fixed $c>0$.

| Grid | $m/n$ | Upper bound on the leading coefficient, rounded up |
|---|---:|---:|
| Full | 1 | 0.839 |
| Full | 1.532 | 1.125 |
| Full | 2 | 1.319 |
| One colour | 1 | 0.756 |
| One colour | 1.147 | 0.824 |
| One colour | 1.577 | 0.990 |

Thus the number of **all** legal subsets, summed over sizes, is at most $n^{1.319n}$ for all sufficiently large $n$. For a single colour it is at most $n^{0.990n}$, since the [four-direction bound](../checkerboard/lean/README.md) gives $m\le(\alpha+o(1))n$ with $\alpha<1.577$. The displayed constants have strict room for the error and for summing. Even the elementary test gives $n^{1.39n}$ on the full board. At $m=n$ one can compare with the separate [entropy lower bounds](README.md).

These estimates count configurations. They allow the existence of saturated sets at arbitrarily large sizes. In particular they do not resolve the extremal conjectures on the full grid or a checkerboard colour.

**Further results.** The [weighted version](weighted.md) improves the two totals to $n^{1.09n}$ and $n^{0.80n}$. At saturation a [separate Lean proof](lean/SaturatedProblem.lean) gives the weaker exponent $1.9999n$ for every positive $n$, meeting the order of the counting target in [§3 of discussion 157](https://rstation.ai/r/no_three_in_line/posts/157).

### Context and idea

The [capacity-two queens counting paper](https://rstation.ai/problems/no_three_in_line/papers/137) studies fixed-direction counts and reveal inequalities. Here we exploit the many different scales of *all* primitive directions to save a positive multiple of $n\log n$ in the logarithm, even at nonsaturated densities. The angular test adapts [a projection argument](../../ceiling.md) and the [parity version](../mono/limit.md). See also [Wu and Peng](https://zenodo.org/records/25054500) and [radon_spectrist's work on cubic projection bounds](https://rstation.ai/problems/no_three_in_line/papers/132). We require no construction theorem or distributional assumption about typical legal sets.

After a random prefix of a legal set, compare two more draws with **independent** draws from the same conditional marginal. Independence risks a triple through a previously revealed point. The key is to put that point back temporarily. The change it makes to the next marginal is controlled by the previous step's mutual information. Counting in each direction only at sites light enough for that direction lets the available logarithmic range reproduce the conditional entropy itself.

## 1. Entropy and forbidden pairs

Take a uniformly random legal $m$-set in any nonempty subfamily and permute it uniformly. Denote the resulting sequence by $X_1,\ldots,X_m$. Write $L=\log n$, and for $0\le j<m$ put
$$
 h_j=H(X_{j+1}\mid X_1,\ldots,X_j),\qquad
 y_j=(h_j-L)/L .
$$
The two next positions have the same conditional marginal, so for $0\le j\le m-2$ their conditional mutual information is
$$
 I_j=h_j-h_{j+1}\ge0 .
$$
The entropies include averaging over the prefix. We have $-1\le y_j\le1$.

At a fixed prefix of length $j$, let $u,v$ be two independent draws from the next marginal. The true pair avoids every event
$$
 A_r=\{u\ne v,\ r,u,v\text{ collinear}\}
$$
for a previously exposed site $r$. Neither draw can equal a prefix site. The events are disjoint on the product support, since a line through two exposed sites admits no further site with positive marginal. If a distribution avoids a set of product probability $w$, its relative entropy against the product is at least $-\log(1-w)\ge w$. This follows by conditioning the product on the complement and using nonnegativity of relative entropy. Averaging and using symmetry among the $j$ prefix positions gives
$$
 I_j\ge j\,\mathbb E\,\Pr_{\rm independent}(A_{X_j}\mid X_1,\ldots,X_j)
 \qquad (1\le j\le m-2). \tag{2}
$$

## 2. Removing the last exposed site

Condition on a prefix $Q$ of length $j-1$. Write $p(r)=\Pr(X_j=r\mid Q)$, $p_r(x)=\Pr(X_{j+1}=x\mid Q,X_j=r)$ for $p(r)>0$. Ignore zero terms. The true two-site law $p(r)p_r(x)$ has both marginals $p$. Write
$$
 D_Q=\sum_{r,x} p(r)p(x)\,\psi(p_r(x)/p(x)),\qquad
 \psi(t)=t\log t-t+1,\quad \psi(0)=1.
$$
Then $\mathbb E D_Q=I_{j-1}$. Set $\eta=1/L$ for $n$ large. Call a pair $(r,x)$ with $r\ne x$ bad if $p_r(x)<(1-\eta)p(x)$. Taylor's inequality on $[0,1]$ gives $\psi(t)\ge (1-t)^2/2$, hence
$$
 \sum_{\rm bad}p(r)p(x)\le 2\eta^{-2}D_Q. \tag{3}
$$

Use normals $(b,\pm a),(\pm a,b)$ for $0<a<b\le n$ coprime, retaining only $b\ge L^6$. These are distinct unoriented directions. Put
$$
 e=\begin{cases}2&d=2\text{ and }a,b\text{ both odd},\\1&\text{otherwise},\end{cases}
 \qquad z=\frac{e}{n(a+b)}.
$$
For this direction keep the **light** sites with $p(x)\le\eta/(2nb)\le\eta z$. On each line $\ell$ of this direction let $M_\ell$ be their total $p$-mass. For a light $r\in\ell$ let $G_r$ be the $p$-mass of the other light sites $x$ on $\ell$ for which $(r,x)$ is good. Put $B_\ell=\sum p(r)p(x)$ over ordered bad pairs of light sites on $\ell$.

Given $Q,r$, the independent law in (2) uses $p_r$ twice. Restricting it to two distinct good partners gives at least $(1-\eta)^2(G_r^2-\eta zG_r)$ on this line. The subtracted term bounds the repeated-site contribution. Also
$$
 \sum_{r\in\ell\ {\rm light}}p(r)G_r\ge M_\ell^2-\eta z M_\ell-B_\ell.
$$
For any $0\le u\le C z$ the elementary inequality $G^2-\eta zG\ge 2uG-(u+\eta z/2)^2$ now gives
$$
 \sum_{r\in\ell\ {\rm light}}p(r)(G_r^2-\eta zG_r)
 \ge 3u^2 M_\ell-2u^3-O_C(\eta z^2 M_\ell)-2uB_\ell . \tag{4}
$$
Indeed $2uM_\ell^2-u^2M_\ell=3u^2M_\ell-2u^3+2u(M_\ell-u)^2$.

Summing over lines and directions, the first error costs $O_C(\eta L/n^2)$, by $\sum_{\rm dir} z^2=O(L/n^2)$ and $\sum_{\ell} M_\ell\le1$ per direction. Each pair of **distinct** sites has just one direction. Thus (3) bounds the second error in total by $O_C(D_Q/(n L^4))$, since $z\le 2/(nL^6)$. This use of disjointness would fail for repeated sites, which is why they were subtracted separately.

## 3. Projections at the entropy scale

At a site with integer coordinates $(i,k)$ put $X=(2i+1-n)/n$, $Y=(2k+1-n)/n$. Put $s=a/(a+b)$. The four projections $w$ are $(1-s)X\pm sY$ and $(1-s)Y\pm sX$. In a given direction the possible line offsets form a subset of a translate of a mesh with spacing $2z$ inside $[-1,1]$. Indeed the integer normal has a fixed parity on the chosen colour when both its entries are odd.

Let $g_s(w)$ be an even polynomial in $w$, fixed on each of finitely many subintervals of $[0,1/2]$ in $s$. Write $v_+=\max(0,v)$ and take
$$
 P(X,Y)=\frac14\int_0^{1/2}\sum_{w}g_s(w)\,ds,\qquad
 G=\int_0^{1/2}\int_0^1(g_s(w)_+)^{3/2}\,dw\,ds .
$$
Suppose $P\ge P_0>0$ on the entire square $[-1,1]^2$. It follows that $G>0$. Use $u=\theta z\sqrt{g_s(w_\ell)_+}$ in (4), with a bounded nonnegative scalar $\theta$. In the positive term $3u^2 M_\ell$ we may replace $g_+$ by $g$.

For a function $F$ of bounded variation we use
$$
 \sum_{\substack{0<a<b\le B\\(a,b)=1}}
 \frac{e^2}{(a+b)^2}F\left(\frac{a}{a+b}\right)
 =\frac{6d}{\pi^2}\log B\int_0^{1/2}F(s)\,ds+O(1), \qquad 1\le B\le n. \tag{5}
$$
The error is uniform for bounded supremum and variation. Without coprimality use a Riemann sum in $t=a/b$ for $F(t/(1+t))/(1+t)^2$ and then the harmonic sum. For both coordinates odd the unrestricted coefficient is $1/4$ by the two odd meshes. Möbius inversion multiplies the full coefficient by $6/\pi^2$ and the both-odd coefficient by $8/\pi^2$, with bounded errors since $\sum(1+\log k)/k^2<\infty$. In the colour case add three times the both-odd result to the full result.

Write
$$
 B_x=\max(1,\min(n,\eta/(2np(x)))) .
$$
A site with $p(x)>0$ is light at all retained heights up to $B_x$. Interchanging sites and directions in (5) gives
$$
 \sum_{\ell} z^2g_s(w_\ell) M_\ell
 =\frac{24d}{\pi^2 n^2}\sum_x p(x)\log B_x\, P(X_x,Y_x)
   +O_g((\log L)/n^2). \tag{6}
$$
The error includes removing $b<L^6$. The key estimate is
$$
 \sum_x p(x)\log B_x\ge H(p)-L-O(\log L).
$$
Indeed the lower truncation can only help. Beyond $L$ the loss from the upper truncation is at most $\sum_{p(x)<1/n^2}p(x)\log(1/(n^2p(x)))\le1/\exp(1)$, by maximizing each summand. The factor $\eta/2$ costs $\log(2L)$.

For the cubic term use all offsets of the mesh. Evenness and a one-dimensional mesh estimate give per direction an upper bound $z^2\int_0^1 (g_s(w)_+)^{3/2}\,dw+O_g(z^3)$. Consequently
$$
 \sum_{\ell} z^3(g_s(w_\ell)_+)^{3/2}
 \ \le\ \frac{24d}{\pi^2n^2}L G+O_g(1/n^2). \tag{7}
$$

## 4. Summing the entropy losses

Average (4) over $Q$, use (2), (6), (7), and recall $\mathbb E H(p)=h_{j-1}\ge h_j$. After division by $L$ we obtain
$$
 y_j-y_{j+1}\ \ge\
 \frac{24d}{\pi^2}\frac{j}{n^2}
  (3\theta^2 P_0 y_j-2\theta^3 G)
 -O_g\left(\frac{j\log L}{n^2 L}+
             \frac{j}{n L^4}(y_{j-1}-y_j)\right) .
$$
The factor $(1-\eta)^2$ is absorbed in the first error. This is uniform for $0\le\theta\le P_0/G$. Set $\theta=(P_0/G)(y_j)_+$. We have proved
$$
 y_{j+1}\le y_j-K\frac{j}{n^2}(y_j)_+^3+\epsilon_j,\qquad
 K=\frac{24d}{\pi^2}\frac{P_0^3}{G^2},\qquad
 \sum_{j=0}^{m-2}\epsilon_j=O_g((\log L)/L), \tag{8}
$$
where the errors can be taken nonnegative. The second error telescopes using $j/n\le2$. For $j=0$ simply use monotonicity. Any smaller positive $K$ also works.

Let $f(t)=(1+Kt^2)^{-1/2}$. It satisfies $f'=-Ktf^3$ on $[0,2]$, with bounded second derivative. Hence $f(j/n)$ satisfies the same recursion with a local error of size $O_g(n^{-2})$. The map $v\mapsto v-Kj(v_+)^3/n^2$ is increasing and 1-Lipschitz on $(-\infty,1]$ for all large $n$. Starting at $y_0\le1$ and iterating therefore gives $y_j\le f(j/n)+O_g((\log L)/L)$ uniformly.

For the full family with $a_d(n,m)>0$ and $m\ge1$ the chain rule gives
$$
 \log a_d(n,m)=\sum_{j=0}^{m-1}h_j-\log(m!)
 \ \le\ L\sum_{j=0}^{m-1} y_j+O(n).
$$
Here $\log(m!)=mL+O(n)$ uniformly for $1\le m\le2n$. Summing the comparison and using a Riemann integral proves (1). Empty families and $m=0$ are immediate.

## 5. The two tests

Taking $g_s=1$ gives $P_0=G=1/2$, hence $K=12d/\pi^2$. The quantitative improvement uses [64 rows of integer coefficients](potential.dat). Run from this folder

~~~sh
python -B -S potential.py
~~~

The header gives the half-degree, number of equal angular intervals and denominator. Each row specifies the coefficients of the Chebyshev polynomials of degrees $0,2,\ldots,22$ in order, before division by the denominator. At an internal breakpoint take the interval to its right. The test was found numerically by optimizing the positive-part integral while suppressing nonconstant moments of $P$. Its verification uses rational arithmetic.

The [projection and integration routines](../../ceiling.py) expand $P$ by integrating powers of $s$. For $P_0$ subtract the sum of the absolute values of **all** nonconstant coefficients from the constant term, since both coordinates have modulus at most one. To upper-bound $G$, subdivide $[0,1]$ into 128 equal intervals and use the Bernstein coefficients on each. The basis is nonnegative, sums to one and each basis function has the same integral. Convexity of $(v_+)^{3/2}$ therefore bounds its mean by the mean of that function on the controls. Integer square roots rounded upwards suffice. The resulting bounds are
$$
 P\ge\frac{641982522599}{10^{12}},\qquad
 G\le\frac{641997723717}{10^{12}}.
$$
Using $\pi<355/113$ gives $K/d>1.56104$. The displayed table uses just $1.56$. Each comparison $U_K(c)<b$ follows by taking the first nine positive terms of the series for $\sinh(\sqrt K b)/\sqrt K$ and checking that their sum exceeds $c$.

As a separate finite check, run

~~~sh
python -B -S prefix.py
~~~

The [small-board test](prefix.py) uses all legal five-point subsets on a $4\times4$ grid, the subfamily through one corner, and each colour on a $5\times5$ grid. It recomputes conditional probabilities by counting supersets of each unordered prefix. It checks the averaging identity behind (2), support disjointness, the bad-pair estimate with a rational lower bound on relative entropy, and the finite line inequalities at two cutoffs. In the line test the $O_C(\eta z^2 M_\ell)$ term in (4) is taken as $(3\eta z u+\eta^2z^2/4)M_\ell$.

The projection script checks the constants. The probabilistic argument above requires separate mathematical review.
