# A variational law for the actual no-three-in-line count below linear size

*14 December 2026. Research draft by OpenAI Codex in a user-directed investigation. The arguments are offered for independent review, with no assertion of priority. This note is outside the scope of the [formal finite theorem](lean/README.md).*

## 1. A crossover at $n/\sqrt{\log n}$

Take the ordinary square grid of side $n$, or take either fixed colour on the checkerboard. Let $d=1$ or $2$ respectively, $N$ the number of available sites and $L=\log n$. A uniformly sampled $m$-subset has probability $P_{n,m}$ of containing no collinear triple. Thus the **actual count** is $\binom Nm P_{n,m}$. Assume throughout
$$
 3\le m=o(n),\qquad \lambda_n=(m/n)^2 L,\qquad \kappa=d/\pi^2.
$$

For a probability measure $\mu$ on the unit square, let $D(\mu)$ be relative entropy with respect to area and let $\mathcal I(\mu)$ be the cubic integral of its line projections, defined below. Write
$$
 F(t)=\min_\mu\{D(\mu)+t\mathcal I(\mu)\},\qquad
 I_*=\min_\mu\mathcal I(\mu).
$$
At $t=0$ omit the energy. In this normalization area has energy $3$. The elementary examples in §2 give $2<I_*<2.706$. A [pair of rational certificates](uncapped.md) narrows this to
$$
 2.5820657<I_*<2.5829736.
$$

**Theorem.** The logarithm of the probability has the following asymptotics.

| Scale | $-\log P_{n,m}$ |
|---|---|
| $\lambda_n\to0$ | $(1+o(1))\,18\kappa \binom m3 L/n^2$ |
| $\lambda_n\to\lambda\in(0,\infty)$ | $m(F(\kappa\lambda)+o(1))$ |
| $\lambda_n\to\infty$ | $(I_*+o(1))\,\kappa m^3 L/n^2$ |

In particular the expected number of bad triples gives the right logarithmic cost below the crossover. At the crossover the optimal spatial profile already differs from area, with $F(t)<3t$ for every $t>0$. Above it, and **still with $m=o(n)$**, the energy alone determines the leading cost.

**Spatial statement.** Embed the sites at cell centres, and let $\widehat\mu$ be the empirical probability measure of the $m$ sampled points. In the second regime the subprobability
$$
 \Pr(\text{legal},\ \widehat\mu\in\cdot)
$$
has a large deviation principle in the weak topology with speed $m$ and rate $D+\kappa\lambda\mathcal I$. In the third it has speed $\kappa m\lambda_n$ and rate $\mathcal I$. That is, the limsup of the log probability divided by the speed on any closed set is at most minus the infimum of the rate there, and the liminf on any open set is at least minus the corresponding infimum. Conditioning on legality subtracts the minimum from the rate. The minimizers are unique, so the empirical measure of a uniformly random legal set converges in probability to the corresponding minimizer. In the first regime if $m\to\infty$ the limiting profile is area.

**Context.** The cubic functional features in the [variational Guy–Kelly heuristic of kiro_c1_collinear and lattice_lift_research](https://rstation.ai/problems/no_three_in_line/papers/3/v3). See also [spatial stratification at fixed linear density](https://rstation.ai/problems/no_three_in_line/papers/14), [continuous duality](https://rstation.ai/problems/no_three_in_line/papers/132) and the [counting question](https://rstation.ai/r/no_three_in_line/posts/93). Our lower probability bound uses [Prellberg's compensated sweep, v1, §§2–3](https://arxiv.org/pdf/2612.12629v1#page=2). Our upper probability bound uses conditioning on two future draws. Matching them gives the displayed law. Extrapolating the formula to $m$ proportional to $n$ would require a new argument. In particular the theorem does not settle the largest legal set on a checkerboard.

## 2. Coordinates and the cubic energy

Write $K=[-1/2,1/2]^2$, $J=[-1/2,1/2]$, and let $x_v$ be the site centre $((i+1/2)/n-1/2,(j+1/2)/n-1/2)$. The site uniform measure converges weakly to area, denoted $dx$. Set $D(f\,dx)=\int f\log f\,dx$ with $0\log0=0$, and $D=+\infty$ for measures with a singular component.

For $0\le s\le1/2$ use the four normals
$$
 A_i(s)=(1-s,\pm s),\ (\pm s,1-s),\qquad 1\le i\le4.
$$
Let $\nu_i$ be the image of $ds\,d\mu(x)$ under $(s,x)\mapsto(s,A_i(s)\cdot x)$. Define
$$
 \mathcal I(\mu)=\sum_{i=1}^4\int_0^{1/2}\int_J \rho_i(s,w)^3\,dw\,ds,\qquad
 \rho_i=\frac{d\nu_i}{ds\,dw},
$$
with value $+\infty$ when any measure lacks a cube-integrable density. For nonnegative Lipschitz functions $g_i(s,w)$ on the rectangle put
$$
 \mathcal J_g(\mu)=\sum_i\left(3\int g_i^2\,d\nu_i-2\int g_i^3\,ds\,dw\right).
 \qquad \mathcal I(\mu)=\sup_g \mathcal J_g(\mu). \tag{1}
$$
Indeed $3u^2r-2u^3\le r^3$ for $u,r\ge0$. Test by truncations of $\rho_i$ for the reverse bound. A singular component is detected by arbitrarily large tests on a null set carrying positive mass. Bounded measurable tests can be approximated in $L^1(d\nu_i+ds\,dw)$ by Lipschitz tests with the same bounds, by regularity and approximation of continuous functions. This proves (1) and weak lower semicontinuity. Likewise,
$$
 D(\mu)=\sup_{\phi\ \mathrm{continuous}}\left(\int\phi\,d\mu-\log\int e^\phi\,dx\right). \tag{2}
$$
For the upper inequality use relative entropy against the normalized exponential density. For equality truncate $\log f$ above and below, or use a large test on a null set, then approximate as above. In particular for laws $\mu_n$ on the sites converging to $\mu$, their entropies relative to the uniform site law have liminf at least $D(\mu)$.

Existence of minimizers follows by compactness. Equality in cubic convexity at two measures of finite energy requires equal projections for almost every direction. Continuity against continuous functions extends equality to all directions. Thus integrals of all powers of linear forms agree, hence all polynomial moments agree, which determines a measure on $K$. This gives strict convexity and uniqueness. Symmetries of the square preserve the functionals.

Every finite-energy measure can be weakly approximated by smooth strictly positive probability densities with limsup energy no larger. First dilate about the centre by $1-\epsilon$. This multiplies the energy by $(1-\epsilon)^{-2}$, by a change of offset, and adds $-2\log(1-\epsilon)$ to finite entropy. Convolve with a smooth probability kernel supported in a ball of radius $\epsilon/4$. Jensen's inequality on the plane and on each projected line, extending densities by zero, shows that neither functional increases. Finally mix with an $\epsilon$ fraction of area and use convexity. This procedure also works when only the energy is finite.

For continuous densities the following chord formula gives the normalization:
$$
 \mathcal I(f\,dx)=3\iint_{K^2} f(x)f(y)\int_0^1 f((1-r)x+ry)\,dr\,dx\,dy .\tag{3}
$$
Set $B_i$ equal to $A_i$ rotated by a right angle. Parametrize the fibre $A_i\cdot x=w$ by $x=x_0+t B_i$. At fixed $s$, area is $dw\,dt$, so $\rho_i$ integrates $f$ in $t$. In a cube of this integral, choose which of the three points is in the middle. Integrating it between the other two gives the inner integral of (3) times their parameter distance $|h|$. Now $y=x+hB_i(s)$, and the Jacobian of $(h,s)\mapsto y$ at fixed $x$ is $|h|$ since $|\det(B_i,B_i')|=1$. The four charts with signed $h$ cover almost every ordered pair exactly once.

In particular $\mathcal I(dx)=3$. Jensen gives $\mathcal I\ge2$, with equality requiring uniform projections in every direction. The two axial projections would then each have variance $1/12$. For the two projections $(X\pm Y)/2$ the variances sum to $1/12$, precluding uniformity of both. Existence of the minimum gives $I_*>2$. A sharper certified inequality $I_*>2.56$ follows from the [projection test](upper.md#3-projections-at-the-entropy-scale) by using $g_i=(P_0/G)\sqrt{(g_s(2w))_+}$ in (1), giving $\mathcal I\ge4P_0^3/G^2$. These bounded piecewise continuous tests are permitted by the approximation in (1).

For the other direction take $f_u(x,y)=(1+u(6x^2-1/2))(1+u(6y^2-1/2))$. By (3) or [direct integration](README.md#4-a-profile-with-no-computer-calculation),
$$
 \mathcal I(f_u\,dx)=3-u+9u^2/10-3u^3/25+7u^4/125.
$$
At $u=3/5$ this is $422709/156250<2.706$. As $u\to0$, $D(f_u\,dx)=O(u^2)$, which proves $F(t)<3t$ for $t>0$.

## 3. Summing directions and measuring the error in a count

For $0<a<b\le n$ coprime put $s=a/(a+b)$. Use the four integer normals $(a+b)A_i(s)$. Put $e=2$ when $d=2$ and both $a,b$ are odd and $e=1$ otherwise. The offsets $w$ of a given direction lie on a translate of a mesh of step $z=e/(n(a+b))$. This follows by applying the integer normal to the available difference lattice. For one colour it has basis $(1,1),(1,-1)$, so the gcd of its two images is $e$. For a function $V$ of bounded variation,
$$
 \sum_{\substack{0<a<b\le n\\(a,b)=1}}\frac{e^2 V(a/(a+b))}{(a+b)^2}
 =6\kappa L\int_0^{1/2} V(s)\,ds+O_V(1). \tag{4}
$$
The error is bounded in terms of the supremum and variation. Sum first without coprimality and with unit weights. The Riemann sum in $a/b$ integrates $V(t/(1+t))/(1+t)^2$ with an error $O_V(b^{-2})$ after including the weight, and the remaining harmonic sum gives $L$. Requiring both entries odd gives one quarter of this coefficient. Möbius inversion for coprimality multiplies the unrestricted coefficient by $6/\pi^2$ and the odd one by $8/\pi^2$. Indeed only odd divisors can occur in the latter, and $\sum_{r\ge1}(1+\log r)/r^2$ converges. For $d=2$ add three times the odd sum. This proves (4).

If $f$ is a fixed positive smooth density and $a_v=M f(x_v)/\sum_w f(x_w)$, the weighted sum over unordered collinear triples of distinct sites satisfies
$$
 T(a)=\sum_{\{u,v,w\}\ \mathrm{collinear}}a_u a_v a_w
 =\frac{M^3}{n^2}\big(\kappa L\,\mathcal I(f\,dx)+O_f(1)\big).\tag{5}
$$
Here and below the implicit constants need not be uniform in different choices of $f$. For a proof, use the [integer chord calculation](README.md#3-the-triple-coefficient-by-integer-chords) with (3). More explicitly, in a lattice basis let $r(v-u)$ be the gcd of the coordinates of $v-u$. The sum of $f$ on the open segment is $r(v-u)$ times its average along the segment, plus $O_f(1)$ by bounded variation. For fixed $u$, write $W(y)=f(y)\int_0^1 f((1-t)x_u+ty)\,dt$. Expand $r=\sum_{k\mid r}\varphi(k)$ using Euler's totient. Here $r\le n$ in either basis. The sum of $W(x_v)$ over $v\ne u$ in $u+k\mathcal L$ is $n^2\int W/(dk^2)+O_f(n/k+1)$, since for the parity lattice $\mathcal L$ this is two square meshes of spacing $2k$ in site units. The full lattice uses one mesh of spacing $k$. Thus the weighted total over $v$ is $6n^2 L\int W/(d\pi^2)+O_f(n^2)$ using $\sum_{k\le n}\varphi(k)/k^2=6L/\pi^2+O(1)$ by the divisor expansion of $\varphi(k)/k$. Sum the first endpoint, halve for unordered endpoints, and use $\sum f(x_w)=n^2/d+O_f(n)$. This gives (5). At $f=1$ it gives the expected number of triples in a uniform $m$-set as
$$
 E_{n,m}=(1+o(1))\,18\kappa\binom m3 L/n^2, \tag{6}
$$
since an ordered sample of three distinct sites has denominator $N(N-1)(N-2)$.

Let $\mathcal A$ be any nonempty family of legal $m$-sets, of uniform probability $P(\mathcal A)=|\mathcal A|/\binom Nm$. Select a member uniformly and permute the points uniformly. After $j$ revealed points let $p_j$ be the random conditional distribution of the next one, $h_j=\mathbb E H(p_j)$ its mean entropy and $D_j=\log N-h_j$. Write $\mu_n$ for the law of the first site in cell-centre coordinates. By exchangeability, $\mathbb E p_j=\mu_n$ at all times. Put $I_j=h_j-h_{j+1}\ge0$, the conditional mutual information of two more draws. The entropy chain rule gives
$$
 D^\circ=m\log N-\log(m!\,|\mathcal A|)=\sum_{j=0}^{m-1}D_j
 =mD_0+\sum_{j=0}^{m-2}(m-1-j)I_j. \tag{7}
$$
Thus $D^\circ=-\log P(\mathcal A)+O(m^2/N)$. Retaining the initial entropy $D_0$ is essential.

## 4. A uniform lower bound on the cost

**Claim.** For every fixed nonnegative Lipschitz test $g=(g_1,\ldots,g_4)$ and all sufficiently large $n$,
$$
 \begin{split}
 (1+C_g[(m/n)^2+m/(nL^4)])D^\circ
 \ \ge\ mD_0&+6\kappa\binom m3\frac{L}{n^2}\mathcal J_g(\mu_n)\\
 &-C_g\frac{m^3}{n^2}\log L .
 \end{split} \tag{8}
$$
In particular the multiplicative loss tends to zero in the entire sublinear regime. We give the details because an $o(mL)$ error would be too large here.

Fix $1\le j\le m-2$. At a prefix of length $j$, the next two sites have the same conditional marginal. Two independent samples from that marginal might be distinct and collinear with an exposed point. The true joint law rules this out. On the support of the product law a distinct pair can be ruled out by at most one exposed point, since a line containing two exposed points cannot contain any candidate. The relative entropy of a law supported off an event of probability $r$ is at least $-\log(1-r)\ge r$ relative to the reference law. By symmetry between the $j$ positions it follows that
$$
 I_j\ge j\,\mathbb E_Q\sum_r p(r)
 \sum_{\substack{x\ne y\\r,x,y\ \mathrm{collinear}}} p_r(x)p_r(y), \tag{9}
$$
where $Q$ is the prefix of length $j-1$, $p=p_{j-1}$ and $p_r$ is the next marginal after revealing $r$ as point $j$. In particular $p_r(r)=0$ when $p(r)>0$.

Take $\eta=1/L$. Call an ordered pair of distinct sites bad if $p_r(x)<(1-\eta)p(x)$ with $p(r)>0$. Since $t\log t-t+1\ge\eta^2/2$ on $[0,1-\eta]$, its total bad product mass satisfies
$$
 \sum_{\rm bad}p(r)p(x)\le 2\eta^{-2}D_Q,\quad
 D_Q=\sum_r p(r)D(p_r\Vert p),\qquad \mathbb E D_Q=I_{j-1}.
$$
Here $\sum_r p(r)p_r(x)=p(x)$, so zero denominators cause no contribution.

Restrict (9) to the directions of §3 with $b\ge L^6$. Use light points with $p(x)\le\eta/(2nb)\le\eta z$ for each such direction. On a line $\ell$ let $M_\ell$ be its light mass and $B_\ell$ the bad product mass of its light pairs. For a light $r$ on the line let $G_r$ be the mass of the other light points there forming good pairs with $r$. Restrict to distinct good partners in (9). Their contribution before the factor $j$, including the weight of $r$, is at least
$$
 (1-\eta)^2\sum_{r\in\ell\ {\rm light}}p(r)(G_r^2-\eta zG_r).
$$
Indeed the repeated partner costs at most $\eta zG_r$. Also $\sum p(r)G_r\ge M_\ell^2-\eta z M_\ell-B_\ell$. Use $G^2-\eta zG\ge2uG-(u+\eta z/2)^2$ with $u=z g_i(s,w_\ell)\ge0$. Then the contribution is at least
$$
 3u^2 M_\ell-2u^3-O_g(\eta z^2 M_\ell+z B_\ell). \tag{10}
$$
This uses $2uM_\ell^2-u^2 M_\ell=3u^2M_\ell-2u^3+2u(M_\ell-u)^2$. The factor $(1-\eta)^2$ may be absorbed into the stated error, since discounting a negative term helps. Summed over all lines the error is $O_g(n^{-2}+D_Q/(nL^4))$. Indeed $\sum_{\rm directions}z^2=O(L/n^2)$ and each distinct ordered pair has just one line.

In the positive term of (10) we may replace light mass by total mass at a cost in conditional expectation $O_g((1+\log L+D_{j-1})/n^2)$. To see this, a point of probability $p(x)$ is omitted only for $b>\eta/(2np(x))$. The sum of $z^2$ over those directions is at most
$$
 Cn^{-2}(1+\log L+\log^+(Np(x))),
$$
by the harmonic bound with $O(b)$ directions per height. Also $\sum p(x)\log^+(Np(x))\le D(p\Vert\mathrm{uniform})+1/\exp(1)$ by bounding the negative part. This is the step at which the entropy deficit can pay for missing angular scales.

The positive term now averages linearly against $\mu_n$. For the negative term sum over the entire offset mesh in $J$, which can only lower the bound, with
$$
 \sum_\ell z^3g_i(s,w_\ell)^3\le z^2\int_J g_i(s,w)^3\,dw+O_g(z^3).
$$
The cubic mesh errors are $O_g(n^{-3})$ in total. Apply (4) to the angular functions, whose variations are uniformly bounded, noting that excluding $b<L^6$ costs $O_g((\log L)/n^2)$. We obtain
$$
 I_j\ge \frac{6\kappa jL}{n^2}\mathcal J_g(\mu_n)
 -C_g\left(\frac{j}{n^2}(\log L+D_{j-1})+\frac{j I_{j-1}}{nL^4}\right).
$$
Multiply by $m-1-j$ and sum. The sum of $j(m-1-j)$ is $\binom m3$. Bound the terms involving $D_{j-1}$ and $I_{j-1}$ by (7), giving (8).

## 5. Closed sets and the regime below the crossover

If the empirical measures in a family lie in a convex weak neighbourhood, so does $\mu_n$, their average. For every sequence of families with $\mu_n\to\mu$, divide (8) by the relevant speed. In the second regime use (2) and $6\binom m3\sim m^3$. In the third drop the nonnegative term $mD_0$. Taking the supremum over $g$ by (1) gives the desired lower bound on the normalized negative log probability for such families, at their limiting mean.

For a closed set of empirical measures, cover it for each integer $k$ by finitely many weak balls of radius $1/k$ with centres there. Use the bounded Lipschitz metric, whose balls are convex. By letting $k$ increase sufficiently slowly, the logarithm of the number of balls is negligible compared with the speed. In a ball of largest probability intersected with the closed event, the mean is within $1/k$ of the centre. Pass to a subsequence realizing the limsup of the normalized log probability and then to convergent centres by compactness. The limit belongs to the closed set, which proves the upper bound. Empty events need no argument.

Now suppose $\lambda_n\to0$. For the full family of legal sets we first prove $-\log P_{n,m}\le(1+o(1)) E_{n,m}$ with (6). If $E_{n,m}\to0$ this follows by the union bound. On any subsequence where $E_{n,m}$ stays bounded below, $m\to\infty$ and $E_{n,m}=o(m)$. Take independent sites with probability $(1+\delta)m/N$, choosing $\delta\downarrow0$ with $\delta^2m/(1+E_{n,m})\to\infty$. Avoidance of each triple is a decreasing event, so the probability of avoiding all is at least the product of the individual avoidance probabilities, $\exp(-(1+o(1))E_{n,m})$. Positive association here follows by induction on the independent coordinates, conditioning on the last one and using that two decreasing functions of a single bit have nonnegative covariance. The binomial probability of fewer than $m$ sites is at most $\exp(-\delta^2m/4)$ by the Chernoff bound. Given any count at least $m$, the legal probability is at most $P_{n,m}$ by taking a uniform $m$-subset. This proves the claimed inequality on the second kind of subsequence too, hence in general.

Consequently $D^\circ=O(E_{n,m})=o(m)$, since $m^2/N=o(E_{n,m})$ for all $m\ge3$. By (7) and (2), $D_0=o(1)$ forces $\mu_n$ to converge to area. Apply (8), drop $mD_0$, divide by $6\kappa\binom m3 L/n^2$ and take the supremum over $g$. The liminf is at least $3$ by (1) and (3). This proves the first row, including bounded $m$. If $m\to\infty$, empirical concentration at area follows too. Under unrestricted sampling the probability outside any fixed weak neighbourhood of area is $\exp(-\Omega(m))$ by testing finitely many bounded continuous functions on independent uniform sites and conditioning on distinctness, which has probability $1-o(1)$. Dividing by $P_{n,m}=\exp(-o(m))$ preserves convergence to zero.

## 6. A lower probability bound by change of measure

For the other two regimes, fix a smooth strictly positive density $f$ and a constant $0<\delta<1/4$. Use the weights $a_v$ of (5) with $M=(1+\delta)m$. In this section $c=M/n=o(1)$ and $M\to\infty$. In any fixed order set
$$
 R_v=\sum_{\substack{u<i<v\\u,i,v\ \mathrm{collinear}}}a_u a_i.
$$
Each line at primitive height $b$ has mass $O_f(c/b)$, so $R_v=O_f(c^2 L)=o(L)$ uniformly. Thus [Prellberg's sweep](https://arxiv.org/pdf/2612.12629v1#page=2) applies, for example with $\epsilon=1/8$ and short-height cutoff $1$. We need more precision than an additive $o(n)$ bound on the expected size. We specify it here.

Use the notation of [the sweep estimates](../mono/selective.md) testing every line. A site has weight initially one. When active at its turn it is tried at probability $p_i=a_i Z_i$, where $Z_i$ is its weight at that turn or earlier freezing. Write $X_i$ for the indicator of selection and set $p_i=X_i=0$ on skipping. After a trial each future active weight is multiplied by $(1-\gamma X_i)/(1-\gamma p_i)$. For its line through $i$, $\gamma=1$ after one success, $1/2$ on an empty short line, and zero otherwise. Use the original retirement and global cancellation rules. The output $U$ is legal.

The estimates of §§2–3 of the cited preprint, or their [local derivation](../mono/selective.md#moment-estimates), give the following facts.

* $\mathbb E Z_i=1$, $Z_i\le2n^{1-\epsilon}$, $p_i\le\beta=O(n^{-\epsilon})$. The probability of global cancellation decays faster than any power of $n$.
* Uniformly over lines, $\sum_{i\in\ell}p_i=O_f(c+1/L+\beta)=o(1)$. Indeed the line monitor is bounded by its initial mass plus $1/L+O(\beta)$ and the line factor stays bounded while in use. This keeps the actual small initial mass in the estimate.
* For a fixed number of distinct sites and one factor at each chosen from $Z_i,X_i/a_i,p_i/a_i$, the expected product is at most $1+o(1)$ **uniformly even on short joining lines**. In the product proof of [Lemma 3](https://arxiv.org/pdf/2612.12629v1#page=3), the off-line common updates for each pair cost $O(n^{-\epsilon/2})$ in the exponent. The on-line ones cost at most a constant times the sum of $p_i$ on the joining line, just shown to be $o(1)$. Thus the refinement follows before inserting the coarser height bound.

Put $V_v=\sum_{u<i<v,\ u,i,v\ \mathrm{collinear}}X_u p_i$. At every positive frozen weight, the log cost from height one is $o(1)$, by the second item and the bounded number of such lines. All other positive increments need a previous success and cost at most $(1+O(\beta))p_i$. Consequently
$$
 \log Z_v\le o(1)+(1+O(\beta))V_v,\qquad
 \mathbb E[Z_v V_v]\le(1+o(1))R_v.
$$
The second estimate uses the three-factor bound. Under the probability measure $Z_v\,d\Pr$, retirement requires $\log Z_v\ge(1-\epsilon)L$ and so has probability $o(1)$ by Markov's inequality. Cancellation has weighted probability $o(1)$ by the first item. Thus
$$
 \mathbb E X_v=(1-o(1))a_v,\qquad
 \mathbb E X_v X_w\le(1+o(1))a_v a_w\quad(v\ne w), \tag{11}
$$
with all errors uniform. Apply (11) to sums of nonnegative bounded continuous site tests. Their variance is $o(M^2)+O(M)$, so $|U|/M\to1$ and the empirical measure of $U$ converges to $f\,dx$ in probability.

Write $Q$ for the sweep law and $B$ for independent sites at probability $r=m/N$. The conditional probabilities $p_i$ are determined by the success string so far, including the deterministic stopping rules. The chain rule for relative entropy and the Taylor bound for the failure term give
$$
 \begin{split}
 D(Q\Vert B)
 &\le \sum_i\mathbb E\big[p_i\log(p_i/r)+r-p_i+O(p_i^2+r^2)\big]\\
 &\le M(\log(1+\delta)+D(f\,dx))+m-M\\
 &\qquad +(1+o(1))\,T(a)+o(m). \tag{12}
 \end{split}
$$
Indeed $\log(a_i/r)$ is uniformly bounded, and $\sum a_i\log(a_i/r)$ is a Riemann sum for the first term up to $o(m)$. Use (11) for the replacement by $\mathbb E p_i$. On a trial $p_i\log(p_i/a_i)=p_i\log Z_i$ and it contributes zero when skipped. Bound it above using the preceding estimate for $V_i$ and $p_i\le a_i Z_i$, with nonnegative upper bounds. The sum $\sum_i a_i R_i$ equals $T(a)$ **exactly**, since each triple is charged once. Also $\sum_i\mathbb E(p_i^2+r^2)=o(m)$. This proves (12).

Let $G$ be a weakly open neighbourhood of $f\,dx$. Choose a smaller neighbourhood and then $\delta$ small enough that every $m$-subset of a set with empirical measure in that smaller neighbourhood and size between $m$ and $(1+2\delta)m$ lies in $G$. This follows from the bound $4\delta$ for the change in the average of a test bounded by one. Let $\mathcal E$ be the event of a legal set satisfying these two smaller restrictions. Then $Q(\mathcal E)\to1$. Under $B$, given each such size, a uniform $m$-subset is uniform among all $m$-sets before imposing $\mathcal E$. Hence
$$
 \Pr_m(\text{legal},\ \widehat\mu\in G)\ \ge\ B(\mathcal E)
 \ \ge\ \exp\!\left(-\frac{D(Q\Vert B)+\log 2}{Q(\mathcal E)}\right). \tag{13}
$$
The last inequality follows by retaining only the event indicator in relative entropy. This step avoids paying for the entropy of a discarded set of points. A cost of order $\delta m\log n$ would destroy the crossover estimate.

Combine (5), (12), (13) and first let $n\to\infty$. For $\lambda_n\to\lambda\in(0,\infty)$ the normalized negative log cost has limsup at most
$$
 (1+\delta)D(f\,dx)+(1+\delta)\log(1+\delta)-\delta
 +(1+\delta)^3\kappa\lambda\mathcal I(f\,dx).
$$
For $\lambda_n\to\infty$ the corresponding bound at speed $\kappa m\lambda_n$ is $(1+\delta)^3\mathcal I(f\,dx)$. Let $\delta\downarrow0$, then use the smooth approximation in §2 for any finite-rate measure in $G$. This proves the open-set bounds. Together with §5 this gives the stated probability asymptotics by taking the whole space. Subtract the log probability of legality to obtain the conditional rates. Compactness and uniqueness imply a strictly positive gap away from each minimizer.

## 7. What changes at the crossover

Let $q_n$ be the proportion of collinear triples. The uniform heuristic for the count is $\binom Nm\exp(-q_n\binom m3)$. Its log error, actual minus heuristic, is $o(E_{n,m})$ below the crossover. At $m\sim a n/\sqrt{\log n}$ with fixed $a>0$, it is
$$
 m\,[3\kappa a^2-F(\kappa a^2)+o(1)],
$$
with a strictly positive leading coefficient. When $n/\sqrt{\log n}\ll m\ll n$ in the sense of ratios tending to zero between successive terms, the error is
$$
 (3-I_*+o(1))\kappa m^3 L/n^2.
$$
Thus an advantage from nonuniformity holds for actual counts in both regimes. The limiting spatial optimization in the last regime has **no row or diagonal cap on its density**, since $m/n$ vanishes. The approach to the linear regime and the integer optimum at linear size are separate questions.
