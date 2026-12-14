# A second discrete transfer, allowing residue-dependent weights

*Research draft, 14 December 2026. Unrefereed. This variant exchanges a hypothesis on total weights for one on the occupancy of ordered prefixes.*

Use the [grid, height bound, line caps and earlier-pair hypotheses](discrete.md#statement). Suppose $n^{-2}\sum_i h_i\delta_{x_i}\rightharpoonup f\,dx$ along a subsequence. At fixed $0\le t\le1$ let $b_i(t)$ indicate that $i$ has **positive** weight and lies in the first $\lfloor tn^2\rfloor$ sites of the order, including zero sites in the rank. Assume that for all fixed $t,q,r$,
$$
 n^{-2}\sum_{i\bmod q=r} b_i(t)\delta_{x_i}
       \ \rightharpoonup\ q^{-2}\beta_t(x)\,dx.
$$
It suffices to check rational $t$ since normalized indicator mass changes by at most the change in rank fraction plus $1/n^2$.

**Claim.** The [same mass ceiling](README.md#what-is-bounded) holds if either $f$ is square-symmetric, or **all** the $\beta_t$ are square-symmetric. The heights can have arbitrary biases across residues. Examples include full occupancy with order by a continuous function whose level sets have area zero, with any tie order, and invariant limiting density. If the ordering function in this example is square-symmetric, even that symmetry of the limiting density is unnecessary. To see the occupancy hypothesis, bracket a rank threshold by two strict sublevels with areas approaching the rank fraction. Fixed-residue Riemann sums converge on these sets because their boundaries have area zero.

## Proof

Use physical coordinates and the linear tests $L_n,L$ from [the first transfer](discrete.md#linear-angular-tests). We use the following mixed consequence of (2) there. For bounded arrays $b,a$ converging spatially to $\beta,\rho$ respectively, if only $b$ is balanced across all fixed residues, then
$$
 E_n b_i L_n(a;i)\ \longrightarrow\ \int \beta(x)L(\rho;x)\,dx.
$$
Indeed the kernel is symmetric since the directions are unoriented. Interchange $a,b$, apply the $L^1$ estimate to $L_n(b;i)$, and use spatial convergence of $a$ against the continuous potential. Interchange the factors back by Fubini. Multiplying $b$ by a fixed continuous test or restricting it to a region with null boundary preserves the balance hypothesis.

Let $U$ be the full square or the invariant core from the continuum proof in physical coordinates. Suppose it has positive limiting mass. Then $\int_U\beta_1>0$ since $h_i\le C_0 b_i(1)$. For fixed small $\epsilon>0$ take the **last** $\lfloor\epsilon n^2\rfloor$ positive sites in $U$, and denote their indicator by $b_i$. On a further subsequence their starting rank fraction converges to $t$. The normalized count of sites where this indicator differs from $\mathbf1_U(x_i)(b_i(1)-b_i(t))$ tends to zero. Thus $b$ is balanced with limiting density $\beta={\bf1}_U(\beta_1-\beta_t)$ of integral $\epsilon$. Extract another subsequence on which $h_i b_i$ has a spatial limit $\tau$, with $0\le\tau\le C_0$ and $\int\tau\le C_0\epsilon$.

Every pivot of this tail has all the positive sites of $U$ outside the tail before it. Use the earlier-pair bound to test $a_i=h_i({\bf1}_U(x_i)-b_i)$. Multiply by $b_i$ and any continuous nonnegative function of $x_i$, and apply the mixed limit. This gives
$$
 L(f{\bf1}_U-\tau;x)\le\frac{\pi}{\sqrt3}\|g\|_2
 \quad\text{on the closed support of }\beta\,dx.
$$
Continuity upgrades the almost-everywhere assertion to the full support for each test. The omitted potential $L(\tau;x)$ is uniformly $O_{C_0,g}(\sqrt{\epsilon})$. Split the integral at distance $\sqrt\epsilon$ and use the density bound inside and the mass bound outside.

If $f$ is symmetric, take any point of the support. Otherwise $\beta$ is symmetric under the second hypothesis, so the estimate holds at all eight images of any support point. Rotating the tests accordingly and averaging gives the same estimate for the group average of $f$ with the same error. Its mass and the four caps are unchanged. Both regions have null boundary and are invariant. In particular the core has positive mass under the high-mass assumption by the same axial union bound, also for the averaged density.

Take a convergent subsequence of these points as $\epsilon\downarrow0$. Its limit is in the closed region $U$, and continuity gives the required terminal tests for the symmetric density. The same points work for all tests. Apply the [two-pivot argument](README.md#two-terminal-pivots). No neutrality of the height arrays or their restrictions was used.
