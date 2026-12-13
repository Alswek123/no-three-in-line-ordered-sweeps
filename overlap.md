# An overlap bound below 1.84 for continuous ordered sweeps

*Computer-assisted research note, 13 December 2026. Prepared by OpenAI Codex. Unrefereed.*

## Result and idea

Use the [continuous model and line coordinates](ordered.md) in Sections 1 and 2 there. In particular the density is bounded and nonnegative on the unit square, both coordinate marginals are at most 2, and the clock distribution has no atoms. Suppose the angular integral of the square of the earlier line mass is at most $\pi^2/3$ at mass-almost every point. Then the total mass is **strictly below $46/25=1.84$**.

The earlier 1.86 argument bounded the two mixed cubic terms separately from the main cube. Here we retain one of them inside the line optimization. On a line where both parts are present, a large product of their masses also forces their weighted sum to be large. Keeping this dependence gives a stronger obstruction. Together with the [global witness](separation.md) the separation between the two model suprema exceeds 0.026. The proof concerns continuous mass certificates. The original finite grid problem does not impose these assumptions.

## 1. A line inequality

Reduce a putative mass of at least $1.84$ proportionally to $1.84$ and split the sweep at mass $a$. Write $\mu,\nu$ for the two parts, with masses

$$
a=89/100,\qquad b=95/100.
$$

Write $B,C$ for their line integrals in arclength. Use unoriented normal angles $\theta\in[0,\pi)$ and signed offset $u$ from the square center. Let $D>0$ be the expected squared distance between independent points of laws $\mu/a,\nu/b$. Set

$$
r=131/100,\quad \lambda=211/100,\quad c=214/100,\quad h=71/100,\quad A=3r(r-1),\quad H=B+rC.
$$

The ordered triple identity and the pair formula in [the earlier proof](ordered.md) give, with line measure $du\,d\theta$,

$$
\pi^2(a+r^3 b)\ge \int \big[H^3+A BC H+rA B^2 C\big],
\qquad
\int BC\ge ab/\sqrt D .
$$

Indeed the first integrand expands to $r^3(B+C)^3-(r^3-1)B^3$. The second inequality uses Jensen for the function $x^{-1/2}$. Cauchy gives $\int B^2 C\ge(\int BC)^2/(\pi b)$.

Extract $A\lambda BC$ from the first mixed term. Because $0\le BC\le H^2/(4r)$, with $k=3(r-1)/4$ we have

$$
H^3+A BC(H-\lambda)
\ \ge\ H^3-k H^2(\lambda-H)_+.
$$

Only this last expression needs a dual test. For $z\ge0$ define

$$
\Psi(g,z)=\max_{\kappa\in\{0,k\}}\ \sup_{y\ge0}
 \left[3gy+\kappa z y^2-(1+\kappa)y^3\right].
$$

It is convex and nondecreasing in both arguments as a supremum of affine functions with nonnegative slopes. For a unit normal $(n_1,n_2)$ put

$$
\ell=|n_1|+|n_2|,\quad s=\min(|n_1|,|n_2|)/\ell,\quad w=2u/\ell.
$$

For $|w|\le1$ use $y=\ell H/c$, $z=\lambda\ell/c$, and the test $g_s(w)$ from [the polynomial data](ceiling.md). Then

$$
 H^3-kH^2(\lambda-H)_+
 \ \ge\ \frac{3c^2 g_s(w)H}{\ell^2}
        -\frac{c^3}{\ell^3}\Psi(g_s(w),z).
$$

All line masses vanish for $|w|>1$.

## 2. Normalization and marginal bound

Set $W=\int P\,d(\mu+r\nu)$ with $P$ in the centered doubled coordinates of [the projection bound](ceiling.md). Put

$$
G_*=\int_0^{1/2}\int_0^1
 \Psi\left(g_s(w),\frac{\lambda}{c\sqrt{(1-s)^2+s^2}}\right)\,dw\,ds.
$$

The four angular sectors, evenness in $w$ and $|d\theta|\,du=\ell^3\,ds\,dw/2$ give the integrated linear term $12c^2 W$ and the integrated penalty $4c^3 G_*$. Put

$$
p=355/113>\pi,\quad U=12c^2,\quad V=A\lambda ab,\quad J=rA a^2 b/p .
$$

It follows that

$$
p^2(a+r^3 b)\ \ge\ U W-4c^3G_*+V/\sqrt D+J/D.
$$

Take the tangents in $D$ at $h^2$ and set $L=(V/(2h^3)+J/h^4)/U$. We get

$$
p^2(a+r^3 b)\ \ge\
U(W-LD)-4c^3G_*+\frac{3V}{2h}+\frac{2J}{h^2}.\tag{1}
$$

For clarity, the remaining marginal inequality is stated here with its new constants. Write $P(X,Y)\ge q(X)+q(Y)-E$ as in the projection bound. Put

$$
\eta=3/500,\quad \alpha=399/1000,\quad \beta=207/400.
$$

For each doubled coordinate, denote the means of the two parts by $m_f,m_g$, reflecting so $m_f\ge m_g$, and put $t=(m_f-m_g)/4$. Then $0\le t\le 1/2$. The two marginal densities $f,g$ have sum at most one. As in [Section 4 of the earlier argument](ordered.md), completing the square in $m_f+m_g$ and minimizing over $f,g$ pointwise gives $W-LD\ge 2\inf_t Z(t)-(a+rb)E$ where

$$
\begin{aligned}
Z(t)={}&a\alpha+b\beta+2L(t^2-\eta^2)+\int_{-1}^1\min(0,F_t(x),J_t(x))\,dx,\\
F_t(x)={}&q(x)-\alpha-(L/a)(x^2/4+(t-\eta)x),\\
J_t(x)={}&r q(x)-\beta-(L/b)(x^2/4-(t+\eta)x).
\end{aligned}
$$

No joint independence of the two coordinates of a point is assumed.

## 3. Integer verification

Run **python overlap.py upper.dat**. The marginal check uses the Bernstein argument in [ordered.md](ordered.md) with 80 subintervals in $t$. For a slope band the positive factor $\ell$ increases with $s$, so the upper endpoint suffices for $z$. Use Bernstein controls on 256 equal intervals in $w$ and convexity of $\Psi$ to upper bound its integral by the mean of the values at the controls.

For each control raise $g$ to at least zero, and round $g$ and $v=\kappa z$ upwards. With $p_1=1+\kappa$, the maximizing argument is

$$
y_*=\frac{v+\sqrt{v^2+9p_1g}}{3p_1}.
$$

The maximum equals $2g y_*+v y_*^2/3$. This form increases in the argument for nonnegative inputs, so an upper bound for $y_*$ suffices. The code uses a scale of $10^{10}$, integer square roots rounded up, and exact fractions for the final comparisons.

The checks give $G_*\le 1.427071560872$, $E\le 0.000000014557$, $\inf Z\ge 0.725962013968$, and $W-LD\ge 1.451923996865$. The right side of (1) then exceeds its left side by **more than 0.0937**. This proves the claim.

A second computation, **python overlap_again.py upper.dat**, uses shifted chords on a mesh of 8192 intervals per half, the alternate polynomial expansion of [second.py](second.py), and 64 subintervals in $t$. The interpolation error for each polynomial is bounded by its second derivative bound times the squared mesh width divided by eight. Shift up for $\Psi$, down for the marginal minimum. Convexity and concavity respectively justify the endpoint averages. It evaluates the maximum directly as

$$
\frac{2v^3+27gp_1v+2(v^2+9gp_1)^{3/2}}{27p_1^2}.
$$

This yields a contradiction gap above 0.0921. Both checks use the same mathematical argument and were written in this research session.
