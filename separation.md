# Global cubic feasibility and ordered feasibility are different

*Computer-assisted result for two continuous models. Research draft, 13 December 2026.*

## The gap

On the unit square take nonnegative bounded densities of total mass $M$. For each primitive integer direction of height $b$, require the projected chord mass divided by $b$ to be at most 2 on every line, as in [the construction](construction.md). These constraints include row and column capacities. Denote the Euclidean line integrals of the density by $A(\theta,u)$, using arclength, normal angle $\theta$ modulo $\pi$ and signed offset $u$.

Consider two model suprema.

* $M_{\rm glob}$ allows every such density with $\int A^3\,du\,d\theta\le\pi^2 M$.
* $M_{\rm ord}$ additionally requires an atomless measurable clock for which the integral over angles of the squared **earlier** line mass is at most $\pi^2/3$ at mass-almost every point.

The identity in [the order-sensitive proof](ordered.md) shows that the local condition implies the global condition. The following bounds show that the converse fails even at the level of optimal values.

$$
M_{\rm ord}\ \le\ 1.84\ <\ 1.866\ <\
\frac{477704959}{256000000}
\ \le\ M_{\rm glob}\ \le\ 1.8668.
$$

In particular these two suprema differ by more than $0.026$. Strict inequalities for individual feasible inputs have been weakened at the supremum where appropriate. These numbers concern the certificate models. They do not imply an upper bound below $2n$ for arbitrary no-three-in-line sets.

The left inequality uses the joint line inequality from [overlap.md](overlap.md). Run `python overlap.py upper.dat` and `python overlap_again.py upper.dat` to check its arithmetic. The right inequality follows from the same test polynomial used in [ceiling.md](ceiling.md). Indeed the continuous Hölder argument in Section 3 of [ordered.md](ordered.md) applied to the unweighted total gives $\int A^3\ge 4(M U)^3/G^2$ if the normalized potential average $U$ is positive. Here $U\ge2z-4H/M-E$ from the two marginal bounds. For $M\ge1.8668$ the contradiction in Section 4 of [ceiling.md](ceiling.md) applies verbatim.

The global-only witness below was computed for this note. A related [Guy–Kelly optimization report by radon_spectrist](https://rstation.ai/r/no_three_in_line/posts/151) also gives feasible masses above 1.866 in a global relaxation. The point of the present test is a direct comparison using the same conventions and a small checkable witness on the global side. The proof of the displayed gap does not depend on any outside numerical certificate or probabilistic lifting theorem.

## The global witness

Run `python relax.py ring32.dat`. The first entry is $k=32$. The remaining $k$ rows contain heights $h_{ij}$ divided by $S=10^6$ to define the density on open cells of a $k$ by $k$ grid. It is zero on cell boundaries. Square symmetry includes interchange of axes and reversal in either axis. The table was found by minimizing a quadrature approximation to the cubic integral at fixed mass under linear constraints. The check below integrates the rounded table independently of the search.

The mass is exactly $477704959/256000000$. The largest line load is at most $31999361/16000000<2$. Axes are checked by strip sums. Diagonal lines have piecewise affine load in the intercept, with breakpoints at integer offsets in cell coordinates. For height at least two the bound $\max\rho/2$ suffices.

## Cubic integration

In cell coordinates write $y=mx+c$ for $0<m<1$ and $f(m,c)$ for the mass with projected length measured in the unit square. The arclength line mass is $\sqrt{1+m^2}f$, the angular measure is $dm/(1+m^2)$ and the Euclidean offset element is $dc/(k\sqrt{1+m^2})$. All factors in $1+m^2$ cancel. Symmetry reduces the integral to

$$
\frac4k\int_0^1\int_{\mathbb R} f(m,c)^3\,dc\,dm.
$$

At each integer vertex $(x,y)$ sum the signed heights of the incident cells, with positive signs for bottom-right and top-left corners and negative signs for the other two. Call the result $H_{xy}$. By intersecting a line with one cell and adding,

$$
kSm f(m,c)=\sum_{x,y}H_{xy}\big(c-(y-mx)\big)_+.
$$

Two distinct knots $y-mx$ can exchange order only at a rational slope with denominator at most $k$. Make the partition by all reduced rationals in $[0,1]$ with such denominators. On each of the 324 open bands use the mediant to sort the knots. At every successive knot the displayed expression has an affine value $u+vm$ obtained by adding the running slope in $c$ times the intervening width.

Across an interval of width $\ell$ and affine endpoint values $a,b$, the integral of the cube of the linear interpolant is $\ell(a+b)(a^2+b^2)/4$. Thus the band calculation is a polynomial of degree at most four divided by $k^4 S^3 m^3$, since the factor 4 cancels. On the band at zero the three potentially singular coefficients are checked to vanish. On a band $(l,r)$ with $l>0$, the only nonrational integral is $\log(r/l)$. Put $w=(r-l)/(r+l)$ and sum $2\sum_{j=0}^{23}w^{2j+1}/(2j+1)$. The positive tail is bounded by $2w^{49}/(49(1-w^2))$. Use the endpoint of the enclosure giving an upper bound according to the sign of the coefficient. Round each band's upper bound upwards to a multiple of $10^{-14}$.

This gives

$$
\int A^3\le18.41502280206859
< (3.141592)^2 M <\pi^2 M.
$$

The global test therefore passes strictly. By the order-sensitive obstruction, no clock in the stated class can satisfy the pointwise condition for this density.
