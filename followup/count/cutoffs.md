# The leading count at linear size with a growing height cutoff

*Research draft by OpenAI Codex, 14 December 2026. This is an analytic argument for review, outside Lean. It uses [Prellberg's compensated sweep](https://arxiv.org/pdf/2612.12629v1#page=2) in its [selective version](../mono/selective.md).*

## 1. The result

Fix the full square ($d=1$) or one checkerboard colour ($d=2$), and write $\kappa=d/\pi^2$. Take $m/n\to c>0$. Let $H=H_n\to\infty$ with $H\le n$ and $\log H/\log n\to\beta$. A direction has height $b$ if a primitive integer normal has maximum absolute component $b$. We compare two requirements on $m$ distinct grid points.

* No three collinear in directions of height at most $H$.
* The same condition, **and** no four collinear in any direction.

Write $P_H$ for the probability of either requirement under uniform sampling of an $m$-subset. With the hypotheses below we get the **same** leading log probability in both problems. They are weaker than the all-direction no-three condition.

Use the unit square $K=[-1/2,1/2]^2$ with the site centres and cubic projection functional $\mathcal I$ of [the sublinear count](sparse.md#2-coordinates-and-the-cubic-energy). For a primitive integer normal $(a,b)$ let $e=2$ if $d=2$ and both entries are odd, and $e=1$ otherwise. Write $\mathcal K_c$ for the probability measures $\nu$ on $K$ with
$$
 (ax+by)_\#\nu\ \le\ \frac{2}{ce}\,dw
 \qquad\text{for every primitive integer normal }(a,b).
$$
The notation means that the distribution of $ax+by$ is dominated by the indicated multiple of Lebesgue measure. Let
$$
 I_c=\min_{\nu\in\mathcal K_c}\mathcal I(\nu).
$$
These are caps on **all fixed** lattice directions, even when $\beta=0$.

**Theorem.** Assume there are $c_0>c$ and $\mu_0\in\mathcal K_{c_0}$ with $\mathcal I(\mu_0)\le U<\infty$. Put
$$
 \gamma=\frac{c_0}{c_0-c},\qquad
 M=U\max_{0\le x\le1}\{\gamma x^2-(\gamma-1)x^3\}
 =U\begin{cases}
 1&\gamma\le3,\\
 4\gamma^3/(27(\gamma-1)^2)&\gamma>3 .
 \end{cases}
$$
If
$$
 0\le\beta<\frac{1}{1+9\kappa c^2 M},\tag{1}
$$
then
$$
 -\log P_H=(\kappa c^3 I_c+o(1))\, n\log H. \tag{2}
$$
The empirical measure of a uniformly chosen qualifying set converges in probability to the unique minimizer in $I_c$. Outside each fixed weak neighbourhood the conditional probability is at most $\exp(-\Omega(n\log H))$. In particular for $H=\lfloor n^\beta\rfloor$ satisfying (1) with $\beta>0$, the log count divided by $n\log n$ tends to $c-\kappa\beta c^3 I_c$.

**Examples.**

1. On the ordinary grid, take $c_0=2$, $\mu_0$ uniform and $U=3$. The density of every primitive integer projection is at most one. At $c=1$ one can take $H=\lfloor n^{1/4}\rfloor$.
2. On one colour, area works with $c_0=1,U=3$. For $c=1/2$ one can take $H=\lfloor n^{2/5}\rfloor$.
3. On one colour the [bounded all-direction density](../checkerboard/wide/solid.md), divided by its mass, works with $c_0=\alpha=1.5768233968738\ldots$. Thus **every fixed $0<c<\alpha$ admits a positive exponent**. One may take $U=14$ using the [angular certificate](../mono/directions.md#2-geometry-and-the-sweep-constant), as explained in §7. At $c=3/2$ this allows $H=\lfloor n^{1/200}\rfloor$. For $\beta=0$ the formula needs no angular certificate, just a finite-energy feasible law at a larger density.

This gives quantitative counts for a partial-direction variant of [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9). It does not cover $\beta=1$ or $c=\alpha$. For an **existence** statement with a larger cutoff on one colour see the [separate direction construction](../mono/directions.md).

## 2. A variational fact about removing mass

Use the four forms $A_i(s)$, $0\le s\le1/2$, of [the projection identity](sparse.md#2-coordinates-and-the-cubic-energy), and write $\rho_{\nu,i}$ for the density of the joint projection in $(s,w)$. We use the same notation for a subprobability. For nonnegative Lipschitz tests $g_i$ put
$$
 P_g(x)=\sum_i\int_0^{1/2}g_i(s,A_i(s)\cdot x)^2\,ds,\qquad
 G_g=\sum_i\int_0^{1/2}\int_{-1/2}^{1/2}g_i(s,w)^3\,dw\,ds .
$$
Thus $\mathcal I(\eta)=\sup_g(3\int P_g\,d\eta-2G_g)$. This holds for any finite positive measure by the same proof. Write $P_\mu$ for $P_g$ with $g_i=\rho_{\mu,i}$ when $\mu$ has finite energy. This is defined $\mu$-almost everywhere and $\int P_\mu\,d\mu=\mathcal I(\mu)$.

The classes $\mathcal K_c$ are weakly compact and convex, since their constraints can be tested against continuous nonnegative functions. Existence and uniqueness of the minimizer follow by lower semicontinuity and strict convexity of finite energy. Moreover $I_{c'}\to I_c$ as $c'\downarrow c$. To see this, mix a minimizer with a proportion $\theta$ of $\mu_0$ so that $(1-\theta)/c+\theta/c_0=1/c'$. The proportion tends to zero and convexity gives the upper estimate. Monotonicity gives the other one.

If $\nu\in\mathcal K_c$, $0\le\eta\le\nu$ and $r=1-\eta(K)$, then
$$
 \mathcal I(\eta)+3Mr\ \ge\ I_c. \tag{3}
$$
Indeed $(\eta+\gamma r\mu_0)/(1+(\gamma-1)r)$ is in $\mathcal K_c$, by the choice of $\gamma$. The triangle inequality in the projected $L^3$ space gives
$$
 \mathcal I(\eta)^{1/3}\ge I_c^{1/3}
      -r[\gamma U^{1/3}-(\gamma-1)I_c^{1/3}].
$$
Apply the tangent bound for the cube at $I_c^{1/3}$, using $0<I_c\le U$ and the defining maximum for $M$. This proves (3). In particular if $\mu$ minimizes, then
$$
 P_\mu(x)\le M\quad \mu\text{-almost everywhere}. \tag{4}
$$
In fact put $\eta=\mu-\epsilon\,\mu|_B$ for a Borel set $B$ in (3), expand the cubic and let $\epsilon\downarrow0$. The derivative is $-3\int_B P_\mu\,d\mu$, as the restricted projections are dominated by those of $\mu$.

A dual form will be useful. For any probability measure $\nu$ and $M'>0$,
$$
 \sup_g \left(3\int \min(P_g,M')\,d\nu-2G_g\right)
 =\min_{0\le\eta\le\nu}\left(\mathcal I(\eta)+3M'(1-\eta(K))\right). \tag{5}
$$
For a fixed test, minimizing its affine expression over submeasures keeps just the part where $P_g\le M'$, proving the $\le$ inequality. For the reverse take a level strictly below the right side. For each submeasure some test gives a value above this level. The submeasures form a compact convex set, so finitely many tests suffice to cover it. Map the set by their affine expressions into Euclidean space. The compact convex image avoids the closed orthant where every coordinate is at most the level. Strict separation gives a convex combination of the tests' values above the level everywhere, since a separating functional bounded above on that orthant has nonnegative coefficients. Replace the test functions by the square root of the same convex combination of their squares, separately for each chart. This is Lipschitz by the norm inequality. The linear terms combine exactly, and the cubic penalty can only decrease by convexity of the $3/2$ power. This single test proves (5).

In particular when $\nu\in\mathcal K_c$ and $M'>M$, (5) is at least $I_c$, and equality requires $\nu$ to be the minimizer. Indeed equality in (3) with $M'$ in place of $M$ forces $r=0$.

## 3. A count bound with the potential clipped

First impose only the height condition. Consider any nonempty family $\mathcal A$ of admissible $m$-sets. Choose a member uniformly, then a uniform order, and take a subsequence on which the first point law $\mu_n$ converges weakly to $\nu$. This mean empirical law has $\nu\in\mathcal K_c$. In each fixed primitive direction the offsets have spacing $e/n$ in the unnormalized coordinate, and their masses are eventually at most $2/m$ each. Testing a nonnegative continuous function and using a Riemann sum proves the assertion.

Write $P(\mathcal A)=|\mathcal A|/\binom Nm$ with $N$ the number of sites. For $\beta>0$ and any $M'>0$ with $\beta(1+9\kappa c^2 M')<1$ we claim
$$
 \liminf\frac{-\log P(\mathcal A)}{\kappa c^3 n\log H}
 \ \ge\ 3\int\min(P_g,M')\,d\nu-2G_g
 \quad\text{for every fixed test }g . \tag{6}
$$
For $\beta=0$ the same bound holds without clipping. In view of (1) we may take $M'>M$ when $\beta>0$.

Here is the mechanism behind the clipping. Let $L=\log n$, $p_j$ the conditional law after $j$ exposures, $h_j=\mathbb E H(p_j)$, $I_j=h_j-h_{j+1}$. For a function of location and surprise write
$$
 \langle a\rangle_j=\mathbb E\sum_{v:p_j(v)>0}p_j(v)a(x_v,s_v),\qquad
 s_v=-\frac{\log(np_j(v))}{L}.
$$
This use of $s_v$ is distinct from the angular variable. By the entropy chain rule
$$
 \frac{-\log P(\mathcal A)}{mL}
   =1-\frac1m\sum_{j=0}^{m-1}\langle s_v\rangle_j+O(1/L). \tag{7}
$$
Indeed $\log N=2L+O(1)$, and sampling without replacement changes $m\log N$ by $O(m^2/N)$. We will charge losses on sites whose surprise stays above a moving threshold. If the surprise is already below that threshold, a time derivative will give the needed inequality there.

## 4. The moving threshold, $\beta>0$

For the test in (6) set
$$
 A(x)=18\kappa c^2\beta\min(P_g(x),M'),\qquad
 C=12\kappa c^2\beta G_g,\qquad R(t)=\int_t^1 u(1-u)\,du.
$$
Choose $\delta>0$ small enough that $\beta+2\delta+\sup A/2<1$. Use an auxiliary parameter $b_0$ uniformly distributed on $[\delta,2\delta]$. For $0\le t\le1$ let
$$
 \psi(t,x)=\beta+b_0+\tfrac12 A(x)(1-t^2),\quad
 \xi(z)=k^{-1}\log(1+\exp(kz)),\quad
 f(t,x,s)=(1-t)(\psi+\xi(s-\psi))-A(x)R(t).
$$
First keep the smoothing parameter $k>0$ fixed. Since $\psi_t=-A(x)t$,
$$
 f_s=(1-t)\xi'(s-\psi),\qquad
 s+f_t=s-\psi-\xi(s-\psi)+t(1-t)A(x)\xi'(s-\psi)
       \le t(1-t)A(x)\xi'(s-\psi). \tag{8}
$$
Here $f_s$ denotes differentiation in surprise. The integrated cost is $A(x)R(0)=A(x)/6$ at initial time, while the largest threshold displacement is $A(x)/2$. This difference explains the factor 9 in (1).

Put $M_j(t)=\langle f(t,x,s)\rangle_j$. For fixed $t,x$ the function
$$
 \Phi(p)=p f(t,x,-\log(np)/L),\qquad \Phi(0)=0
$$
is concave for $L>k$, since $\Phi''=(f_{ss}/L-f_s)/(Lp)$ and $0\le f_{ss}\le k f_s$. The conditional mean of the next marginal is the current marginal. Thus $M_j(t)-M_{j+1}(t)$ is the expected sum of nonnegative gaps between tangents to $\Phi$ and its values after one more draw, separately for each site. If the probability drops from $p>0$ to zero this gap is $p f_s/L$.

Fix $0<\epsilon<\delta/2$. Call a site high at prefix $j-1$ if $s_v\ge\psi(t,x_v)+\epsilon$. With $t_j=j/m$ we have, at $t=t_j$ for $1\le j\le m-2$,
$$
 M_j(t)-M_{j+1}(t)\ge
 \frac{t(1-t)}m
 \big(\langle A(x)\mathbf1_{s_v\ge\psi(t,x)+\epsilon}\rangle_{j-1}-C\big)
 -E_j,\qquad
 \sum_j E_j\le O_g(e^{-k\epsilon/2})+o(1). \tag{9}
$$
Here $E_j\ge0$ and the bounds are uniform in $b_0$. We give details to track the extra weight and the two successive prefixes.

Take a prefix of length $j$ and two independent samples $x,y$ from the next law. A distinct pair collinear with an exposed point makes the second candidate impossible after the first. In the gap calculation charge $f_s/L$ on the candidate made impossible. On the product support at most one exposed point can rule out any such pair. As in [the two-draw inequality](sparse.md#4-a-uniform-lower-bound-on-the-cost), symmetry lets us charge the most recently exposed point $r$ and multiply by $j$. Condition one step earlier, with $p=p_{j-1}$, $p_r=p_j$ after $r$. The product weight is $p(r)p_r(x)p_r(y)$. We may interchange $x$ and $y$ so the extra factor is $f_s(t,x,s(p_r(x)))/L$.

Require $r,x,y$ to be high in the earlier law and the ratios $p_r(x)/p(x),p_r(y)/p(y)$ to lie in $[1-1/L,1+1/L]$. The new surprise of $x$ changes by $O(L^{-2})$, giving $f_s\ge(1-t)(1-e^{-k\epsilon/2})$ eventually. Given the earlier prefix $Q$, the bad ordered pairs have product mass at most $4L^2D_Q$ by the two-sided inequality for $v\log v-v+1$ near one, with $\mathbb E D_Q=I_{j-1}$. Use coprime directions of heights $L^6\le b\le H$, with $0<a<b$, slope coordinate $s=a/(a+b)$ and offset step $z=e/(n(a+b))$. High sites have
$$
 p(v)\le n^{-1-\beta-\delta}\le z/L
$$
eventually. Thus the line calculation in [§4, equation (10)](sparse.md#4-a-uniform-lower-bound-on-the-cost) applies with the high submeasure and $u=z g_i(s,w_\ell)$. Explicitly, if $M_\ell$ is its mass on a line, $G_r$ the mass of other good high partners of $r$, and $B_\ell$ the bad high pair mass, sum $G_r^2-(z/L)G_r$ against the high $p(r)$. The first moment of $G_r$ is at least $M_\ell^2-(z/L)M_\ell-B_\ell$. Tangency at $u$ gives the lower bound $3u^2M_\ell-2u^3-O_g(z^2M_\ell/L+zB_\ell)$ after allowing for the two good ratios. Each distinct pair has a single line.

Now sum by [the angular identity (4)](sparse.md#3-summing-directions-and-measuring-the-error-in-a-count) through height $H$. The cubic term uses the entire offset mesh. The linear term uses only high sites, with no subsequent replacement by an unconditional marginal. Before the extra factor $j(1-t)(1-e^{-k\epsilon/2})/L$, the result is at least
$$
 \frac{6\kappa\log H}{n^2}
 \big(3\langle P_g\mathbf1_{\mathrm{high}}\rangle_{j-1}-2G_g\big)
 -O_g((\log L)/n^2+I_{j-1}/(nL^4)).
$$
The errors after multiplication sum to $o(1)$ by $\sum I_j\le2L$. We can reduce $P_g$ to $\min(P_g,M')$. Using $m/n\to c$, $\log H/L\to\beta$ and boundedness of the bracket proves (9).

To sum (9) average over $b_0$. For any site, time and surprise, the average absolute difference between the indicator in (9) and $\xi'(s-\psi)$ is at most $(\epsilon+2/k)/\delta$. This follows by integrating the error against the step function over the shift interval. This averaging avoids any assumption about atoms in the surprise distribution. With the smooth derivative in place of the indicator we may shift the right side from index $j-1$ to $j$ by reindexing the sum and changing time by $1/m$. The cost is $O_{k,g}(1/m)$ in total. Hence (8) gives a lower bound for the averaged sum of the left sides of (9), including the nonnegative term at $j=0$, of
$$
 \frac1m\sum_{j=0}^{m-1}
 \mathbb E_{b_0}\langle s_v+f_t(t_j,x,s_v)\rangle_j
 - C/6 - O_g(e^{-k\epsilon/2}+(\epsilon+2/k)/\delta)-o(1).
$$
The endpoint additions are harmless, since $s_v$ has uniformly bounded first absolute moment. Indeed $s_v\ge-1$ and $\langle(s_v-1)_+\rangle_j\le1/(\exp(1)L)$ by maximizing $p\log(1/(n^2p))$.

On the other hand the sum telescopes, before averaging, to
$$
 M_0(0)-M_{m-1}(t_{m-2})+
 \frac1m\sum_{j=0}^{m-1}\langle f_t(t_j,x,s_v)\rangle_j +o(1).
$$
Taylor's estimate is uniform in expectation for fixed $k$ by the same moment bound. The subtracted term is bounded below by $-O_g(m^{-2})$. Since $\psi(0,x)<1$ and $\xi(z)\le z_++(\log2)/k$, the initial term is at most
$$
 1-\tfrac16\int A\,d\mu_n+(\log2)/k+O(1/L).
$$
Cancel the time derivatives after averaging. Let $n\to\infty$, then $k\to\infty$, then $\epsilon\downarrow0$. Equation (7) gives a liminf for $-\log P(\mathcal A)/(mL)$ of at least $(\int A\,d\nu-C)/6$. This is (6).

## 5. The slower cutoffs and concentration

For $\beta=0$ put $B=\log H\to\infty$. Retain heights $B^6\le b\le H$ in the unweighted calculation of [the sublinear estimate](sparse.md#4-a-uniform-lower-bound-on-the-cost), using tolerance $1/B$, light threshold $1/(2nbB)$ and no factor $f_s/L$. For $D_j=\log N-h_j$ the expected omitted mass at any height up to $H$ is at most
$$
 \frac{D_{j-1}+1/\exp(1)}{\log(N/(2nHB))}=O((1+D_{j-1})/L).
$$
This follows by bounding the negative part of $p\log(Np)$ and using $B=o(L)$. Thus the analogue of the last directional estimate, before the factor $j$, is
$$
 \frac{6\kappa B}{n^2}(3\int P_g\,d\mu_n-2G_g)
 -O_g\left(\frac{\log B}{n^2}+
 \frac{B(1+D_{j-1})}{n^2 L}+\frac{I_{j-1}}{n B^4}\right).
$$
This lower-bounds $I_j/j$. Sum with weights $j(m-1-j)$. As in [equation (7) of the same note](sparse.md#3-summing-directions-and-measuring-the-error-in-a-count), $\sum D_j=-\log P(\mathcal A)+O(1)$ dominates $\sum(m-1-j)I_j$. The summed errors are $o(nB)+O_g(B/L+B^{-4})\sum D_j$. Absorb the latter and use $6\binom m3\sim c^3n^3$. This proves (6) without clipping.

Consequently any sequence of families with a limiting mean law has liminf normalized cost at least $I_c$. For positive $\beta$ use (5) with $M'>M$ chosen under (1). For zero $\beta$ use the untruncated dual formula. In either case equality of the limit with $I_c$ forces the limiting mean to be the minimizer.

The same conclusion gives a strict cost gap on any closed set of empirical laws avoiding the minimizer. Otherwise cover that set by bounded Lipschitz balls centred there, with radii tending to zero slowly enough that the log number of balls is $o(n\log H)$, using compactness. Restrict to a ball of largest probability within the closed set, along a sequence approaching cost $I_c$. Its conditional mean is within the ball radius of the centre by convexity. A subsequential limit of centres belongs to the closed set, contradicting the preceding paragraph. Once we give a matching construction, this proves the asserted conditional concentration.

## 6. Reaching the bound

We give the construction even with the no-four condition. First we need a smooth trial law with nearly minimal energy, uniform slack in the line caps and bounded projected potential on its positive set.

Choose $c<c''<c'<c_0$ both close to $c$, and a minimizer $\mu$ for $I_{c'}$. Let $M(c')$ denote the maximum in §1 with $c'$ in place of $c$. By (4) applied at $c'$, $P_\mu\le M(c')$ almost everywhere for $\mu$. The bound is continuous in $c'$. Contract $\mu$ by $1-h$ about the centre and convolve with a smooth probability kernel in a ball of radius $h/4$, obtaining a compactly supported smooth density $u_h$ inside the square. It satisfies all caps at $(1-h)c'$ and its projected densities converge in $L^3(ds\,dw)$ to the original projected densities. Indeed contraction is a dilation in $w$ and the projected kernels are probability kernels supported in $|w|\le h$. The assertion follows first for continuous compactly supported functions on the extended strip and then in $L^3$ by approximation and the uniform operator norm bound.

Couple $X_h$ of density $u_h$ to $X$ of law $\mu$ by the same contraction and independent noise. Then
$$
 P_{u_h\,dx}(X_h)\longrightarrow P_\mu(X) \quad\text{in }L^1.
$$
For each chart approximate $\rho_{\mu,i}$ in $L^3$ by a bounded continuous $g_i$. The cost of replacing the squared projected density for $X_h$ by $g_i^2$, in expected absolute value after integrating in angle, is at most
$$
 \|\rho_{h,i}\|_3\|\rho_{h,i}-g_i\|_3
      (\|\rho_{h,i}\|_3+\|g_i\|_3)
$$
by Hölder, with $\rho_{h,i}$ the projected density of $u_h$. The same bound holds at $X$. The continuous integrands converge under the coupling, which proves the claim.

For any fixed $\varepsilon>0$ cut $u_h$ down smoothly, keeping it where $P_{u_h\,dx}\le M(c')+\varepsilon$ and setting it to zero where $P_{u_h\,dx}\ge M(c')+2\varepsilon$. Indeed its potential is smooth by integration along lines of a smooth compactly supported function. The lost mass tends to zero. Renormalizing now gives a smooth density $u$ with strict uniform slack in the caps at $c''$, energy at most $I_{c'}+o(1)$, and
$$
 \sup_{x:u(x)>0}P_{u\,dx}(x)\le M(c')+3\varepsilon
$$
for sufficiently small $h$. Restriction decreases projections pointwise and the renormalization costs a factor tending to one. In particular, the parameters can be chosen so
$$
 3\kappa(c'')^2\beta\sup_{u>0}P_{u\,dx}<1, \tag{10}
$$
by (1). For $\beta=0$ the bound in (10) is automatic.

Give each available site mass $a_v=c''n\,u(x_v)/\sum_w u(x_w)$, initially in any fixed order. The maximum mass is $O_u(1/n)$. On each line with integer normal $(a,b)$ the mass is $c'' e$ times the projected density in coordinate $ax+by$ plus $O_u(1/n)$, uniformly in the line. This follows by a one-dimensional Riemann sum along the primitive step, doubled on one colour when the step switches parity. Equivalently in a chart with offset mesh $z$ the mass is $c'' n z\rho_{u\,dx,i}(s,w)+O_u(1/n)$. The Riemann error uses bounded variation along all lines. There is therefore a fixed gap below two on all lines.

Test the directions of height at most $H$. For each positive pivot the sum $R_v$ of products of masses of earlier pairs collinear with it in tested directions is at most half the sum of squared line masses, giving
$$
 R_v\le 3\kappa(c'')^2(\log H)P_{u\,dx}(x_v)+O_u(1). \tag{11}
$$
The total weighted sum of tested unordered triples is
$$
 T=\sum_v a_v R_v
   =\kappa(c'')^3 n(\log H)\mathcal I(u\,dx)+O_u(n). \tag{12}
$$
For (11) use the angular identity (4) of [the sublinear proof](sparse.md#3-summing-directions-and-measuring-the-error-in-a-count) at $H$, with smooth tests uniform in the pivot. There are $O(b)$ directions of height $b$, each of load $O_u(1/b)$, so all cross terms from the Riemann errors cost $O_u(1)$. For (12) sum one sixth of the line-mass cubes. Repeated-site terms cost $O_u(1/n)$ times the sum of line-mass squares, or $O_u(1/b)$ per direction since the total mass is $c''n$. Replacing loads by $c''n z\rho$ in a cube costs $O_u(1/(nb^2))$ per offset, with $O(nb)$ offsets. The sum of $\rho^3$ over the full offset mesh is its integral divided by $z$ plus $O_u(1)$, with the same estimate at empty fibres by extending the Riemann comparison to every offset on that mesh. Thus the leading term per direction is $(c''n)^3z^2\int\rho^3/6$. Angular summation gives (12). Height one costs $O_u(1)$ and $O_u(n)$ respectively.

By (10) and (11) the [selective sweep](../mono/selective.md) applies with a fixed positive margin. Let $Q$ be its output law. It has $|U|/n\to c''$ in probability. To see concentration, the one-site probabilities are $(1-o(1))a_v$ uniformly. The two-site bound is $O_u(a_v a_w)$, improving to $(1+o(1))a_v a_w$ at joining heights above $\sqrt n$. Lower heights through a fixed site carry $O_u(\sqrt n)$ mass in total, so the variance is $o(n^2)$. Untested lines of heights greater than $H$ contain only $O_u(n/H)$ selected quadruples in expectation. Indeed at height $b$ sum the fourth powers of the line masses using $O_u(1/b)$ as a maximum, total mass $c''n$ per direction, $O(b)$ directions and the joint moment bound. Delete one site per surviving forbidden quadruple. With probability tending to one, the original output has an $m$-subset satisfying both requirements. Its size before deletion is at most $2n$ by the row test.

Let $B$ be the product law at probability $r=m/N$. The chain rule and [the entropy calculation for a selective sweep](README.md#1-an-entropy-inequality) give
$$
 D(Q\Vert B)\le(1+o(1))T+O_u(n).
$$
For explicit details, $a_v/r=O_u(1)$ and the total failure contribution to the relative entropy is at most $N(-\log(1-r))=O(n)$. The only remaining positive cost is bounded by $\sum_v\mathbb E[p_v\log Z_v]$ up to $O_u(n)$, with $p_v$ the conditional trial probability, $Z_v$ the frozen weight, and skipped trials contributing zero. The short tested lines cost $O_u(1)$ in log weight per site. Other positive increments are at most $(1+o(1))p_i$ when a previously selected site shares the tested line. Use $p_v\le a_v Z_v$ in this nonnegative bound. By the [three-factor estimate](../mono/selective.md#moment-estimates), $\mathbb E[Z_v X_j p_i]\le a_j a_i(1+O_u(1/b+1/L))$ for a tested triple $j<i<v$ of height $b$. Summing the errors costs $O_u(1)$ per pivot before multiplying by $a_v$, by the same line count as (11). Thus (12) is the main relative entropy cost. No lower bound on the nonzero $a_v$ is used.

Let $\mathcal E$ be existence of a qualifying $m$-subset and original size at most $2n$. Then $Q(\mathcal E)\to1$. Keeping only the event indicator gives $-\log B(\mathcal E)\le(D(Q\Vert B)+\log2)/Q(\mathcal E)$. Given any size from $m$ to $2n$ the product law is uniform at that size. Taking a uniform $m$-subset hits a qualifying subset with conditional probability at least $2^{-2n}$ on $\mathcal E$, and before imposing that event the resulting $m$-subset is uniform. Hence $P_H\ge2^{-2n}B(\mathcal E)$ even with the no-four condition. The loss of $O(n)$ is negligible compared with $n\log H$. Letting $c'',c'\downarrow c$ and using continuity of $I_c$ proves the required limsup. The lower cost bound and concentration from §5 now finish the theorem.

## 7. The checkerboard input and numerical examples

For the third example $c_0=\alpha$, the all-direction solution has mass $\alpha$ and projected density bounded by $2/e$ in the unnormalized integer coordinate. Normalize by $\alpha$ to obtain $\mu_0$. A bounded compactly supported density already implies finite energy. For the explicit $U$, order the unnormalized density by increasing maximum absolute coordinate. The [angular bound of 7](../mono/directions.md#2-geometry-and-the-sweep-constant) bounds, at each positive pivot, $3\kappa$ times the sum over four charts of the angular integrals of the squared earlier projected densities. In going from slope $t$ to $s=t/(1+t)$ the squared projection rescales by $(1+t)^2$ and the angular element by $(1+t)^{-2}$. The closed band majorant in the cited computation dominates the true prefix.

Integrate this inequality against $\mu_0$. On almost every projected line the order has no atoms, so averaging the square of the earlier load against the line density gives one third of its cube. Indeed the only constant segments of the clock lie on horizontal or vertical lines, a null set of angles. By the normalization we obtain
$$
 \kappa\alpha^2\mathcal I(\mu_0)\le7,\qquad
 \mathcal I(\mu_0)\le\frac{7\pi^2}{2\alpha^2}<14.
$$
For $c=3/2$ even $c_0=1.5768$ works with this same law, giving $\gamma=20.53125$, $M<47.1$ and $1+9\kappa c^2 M<200$. The two uniform examples use $M=3$ and give $1+27/\pi^2<4$ and $1+13.5/\pi^2<5/2$ respectively. All these comparisons use just $3.14<\pi<355/113$.
