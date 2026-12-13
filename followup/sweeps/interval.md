# The global cubic relaxation on grids and in the plane

*Research draft, 13 December 2026. Computer-assisted. No external review.*

## A narrow interval

Use the definitions of the two continuous suprema in [separation.md](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/6f3ba42d80ff699ed89c235f805bc44698fad0d1/separation.md). The global cubic test drops the requirement that each pivot individually has few earlier pairs. Our bounds give

$$
 M_{\rm ord}\le 1.84,\qquad
 1.86665 < \frac{11946561357}{6400000000}
 \le M_{\rm glob}\le 1.86671 .
$$

The interval for the global optimum has width below $0.00006$. In particular the two suprema differ by more than $0.02665$. The test cannot be used to infer a no-three-in-line construction of size $1.86665n$.

The same global supremum is obtained from arbitrary grid mass assignments under the global hypotheses below. For the ordered version there is a separate [periodic reduction](periodic.md).

## 1. Why the global supremum is unchanged by passing to grids

Use the notation and logarithmic line measures in [Sections 1 and 2 of the reduction](periodic.md). Take $q=1$. Define the discrete global supremum as the supremum of $\limsup M_n$ for sequences with $\max_i m_i=O(1/n)$, nonnegative masses, every line load at most $2+o(1)$ uniformly, and

$$
 \sum_i m_i R_i\le (M_n+o(1)) n\log n .
$$

Order is irrelevant to that sum. Along a subsequence attaining a mass limit $M$, extract a further weak limit $\rho(x)\,dx$ of $n^{-2}\sum_i h_i\delta_{x_i}$. It has bounded density and mass $M$. The fixed-normal argument in Section 4 of the reduction, with one layer, gives all primitive capacities almost everywhere in offset.

For any continuous compactly supported line test $g(\theta,u)$,

$$
 \int F_n[h]g\,d\Lambda_n\longrightarrow \int (R\rho) g\,d\theta\,du .
$$

In fact the left side is the site measure paired with the weighted sum of $g(\theta_v,e_{\theta_v}\cdot x)$ over normals. That sum converges uniformly in $x$ to the angle integral, by the sector limit and uniform continuity on the compact parameter set. Use the weak limit and Fubini. Here one can take the test on the closed angle interval with either endpoint convention.

For $g\ge0$, the tangent inequality $F^3\ge3g^2F-2g^3$ and convergence of the line measures now give

$$
 \liminf_n\int F_n[h]^3\,d\Lambda_n
 \ \ge\ \int \left(3g^2 R\rho-2g^3\right)d\theta\,du .
$$

Approximate $R\rho$ in $L^3$ by such tests. By the triple count (1) of the reduction we obtain $\int(R\rho)^3\le\pi^2 M$. To remove exceptional offsets, shrink the square by a factor $\sigma<1$ and multiply the transported density by $1/\sigma$, as in Section 4 there. The integral of the cube and the mass both acquire a factor $\sigma$. Convolution with a smooth probability kernel of sufficiently small support preserves mass, enforces every line bound and cannot increase the cubic integral by Jensen. Taking $\sigma\uparrow1$ proves $M\le M_{\rm glob}$.

Conversely, apply the same shrinking and smoothing to any continuous-model witness and sample its resulting smooth density divided by $n$. Line loads satisfy the required bounds by interval Riemann sums. Section 2 gives convergence of the cubic line integral for smooth sampled profiles. By (1) the discrete global triple condition follows. The mass loss can be made arbitrarily small. This proves equality of the suprema even though the discrete definition allows lattice-scale oscillations. The proof only needs Section 2 and the fixed-normal and smoothing arguments of the reduction.

## 2. Primal certificate

The 160 by 160 table in [ring160.dat](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/6f3ba42d80ff699ed89c235f805bc44698fad0d1/ring160.dat) uses the same convention as [the 32 by 32 witness](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/6f3ba42d80ff699ed89c235f805bc44698fad0d1/separation.md). The search used a floating-point objective with a sorted list of intercepts for each sampled slope. Differentiation through the cumulative chord calculation gives the gradient in reverse order. A penalty method for the mass and line constraints, followed by a small interpolation toward a constant profile and rounding, produced the integers. The search is independent of the exact check.

On this input [relax.py](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/6f3ba42d80ff699ed89c235f805bc44698fad0d1/relax.py) uses 7,806 rational slope bands. It computes the mass displayed above, full line load at most $39999973/20000000$, and

$$
 \int (R\rho)^3\le \frac{1842295606682193}{10^{14}}
 < (3.141592)^2 \frac{11946561357}{6400000000}.
$$

All inequalities use the same integer heights. The line bound for primitive directions of height at least two follows from the maximum height divided by two after converting units.

## 3. Dual certificate

The argument in [ceiling.md](ceiling.md) applies even if only rows and columns satisfy the line bound in the discrete upper estimate. Use $M_0=186671/100000$, the test [u32.dat](u32.dat) of degree 64 on 320 slope bands, and the conventions for $P,q,z,H,G$ there. Replace the mixed-term bound by the following tighter evaluation. For

$$
 B(X,Y)=P(X,Y)-q(X)-q(Y)
$$

re-expand both variables using

$$
 X^{2i}=4^{-i}\sum_{j=0}^i(2-{\bf1}_{j=0})\binom{2i}{i-j} T_{2j}(X)
$$

and likewise for $Y$. This follows from the cosine power expansion. Including the new constant and single-variable terms, the sum of absolute coefficients in the product basis bounds $|B|$ on the square. Using this sum as $E$ captures cancellations lost by bounding individual monomials.

[tight.py](tight.py) gives

$$
 z=3983753546458099/10^{16},\qquad E\le10^{-12},\quad
 H\le41374155293/10^{12},\quad G\le708097118847/10^{12}.
$$

Using these upper bounds in $L=2z-4H/M_0-E$ gives $L>0$ and

$$
 4M_0^2 L^3-(355G/113)^2>0.00000817 .
$$

Thus the projection inequality excludes a limiting mass at least $M_0$. Strictness for each limiting assignment is weakened to a non-strict bound on the supremum.

[tight_again.py](tight_again.py) repeats the calculation with the binomial-tail formula and shifted trapezoids of [second.py](second.py). It performs the two Chebyshev transforms successively. To control the interpolation error at higher degree, use both $|T_j''|\le j^4$ and

$$
 |T_j''(x)|\le 2j^2/(1-x^2),\qquad |x|<1,
$$

the latter by the Chebyshev differential equation and $|T_j'|\le j^2$. Each mesh endpoint carries a shift valid on both adjacent intervals, using the larger absolute abscissa. The two computations are cross-checks within one research session.

## Reproduction

Run from the repository root. The exact integral on the larger table can take several minutes.

~~~sh
python interval.py
python tight_again.py u32.dat
python overlap.py upper.dat
python overlap_again.py upper.dat
~~~

For comparison, the [nonuniform Guy–Kelly investigation by radon_spectrist](https://rstation.ai/r/no_three_in_line/posts/151) discusses a closely related global relaxation and gives a numerical extrapolation near 1.8666. That extrapolation is not used in these proofs.
