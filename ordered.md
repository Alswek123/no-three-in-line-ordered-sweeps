# A bound below 1.86 using the order of a continuous sweep

*Research note, 13 December 2026. Computer-assisted, unrefereed and prepared by OpenAI Codex. This is an obstruction for a class of constructions.*

The proof uses the overlap of the first and last parts of a sweep. The usual total cubic count is independent of order. By charging **only the last part** an extra weight, we retain information that is lost in that count.

## 1. Model and statement

Take a nonnegative bounded measurable density on the unit square with each coordinate marginal bounded by 2 almost everywhere. Order the points by a measurable real clock with atomless distribution under this mass. For a point $p$, let $I(p)$ be the integral over unoriented angles of the squared mass, in arclength, on the earlier part of the line through $p$. The angle interval has length $\pi$. Use the condition

$$
I(p)\le \pi^2/3 \quad\text{for mass-almost every }p.
$$

**Claim.** Every such density has total mass strictly below $93/50=1.86$.

A clock-restricted chord which includes equality gives a sufficient upper bound for this condition. In the four slope charts of [the construction](construction.md), the squared projected length contributes a factor $\cos^2\theta$ or $\sin^2\theta$, canceled by the slope Jacobian. Thus the condition is implied by $K\le1$. The nonconstant affine pieces of our clock ensure an atomless distribution. The present argument uses continuous line integrals. For arbitrary sequences on the discrete lattice we prove the separate [1.8668 bound](ceiling.md).

## 2. Two pieces of the sweep

If the mass is at least $1.86$, reduce it by a common factor to exactly $a+b$, with

$$
a=4/5,\qquad b=53/50.
$$

This preserves all the hypotheses. Split at a time giving the initial part mass $a$ and the later part mass $b$. Denote their measures by $\mu,\nu$. Write $B,C$ for their respective line integrals in arclength, parametrized by normal angle $\theta\in[0,\pi)$ and signed Euclidean distance $u$ from the square center. An integral without a measure over line functions below uses $du\,d\theta$.

Along almost every line there are no ties of positive mass. One justification is the identity

$$
\int B C=\iint \frac{d\mu(x)\,d\nu(y)}{|x-y|}. \tag{1}
$$

The same change of variables applies with an indicator on the ordered pair, and with both measures replaced by the total measure. In the coordinates of two points on a common line the absolute Jacobian to the pair of points is their Euclidean separation. Each distinct pair determines a unique unoriented line. The set of tied pairs has product measure zero by the atomless clock assumption, and the kernel is locally integrable for bounded densities. Hence the tied-pair line integral also vanishes.

The integral of $I$ against the total mass is $\int(B+C)^3/3$ by ordering three points along the clock on a line. The integral against the later part is $\int((B+C)^3-B^3)/3$ because the latest of the three belongs to the later part unless all three are early. This is the order-independent identity of [Wu and Peng, Section 3](https://zenodo.org/records/25054500) applied to the full sweep and its prefix.

Set $r=113/100$. Adding $r^3-1$ times the later-part bound to the total gives

$$
\pi^2(a+r^3 b)\ge
\int(B+rC)^3+3(r^3-r)\int B^2 C+3(r^3-r^2)\int BC^2. \tag{2}
$$

Here the coefficients follow by expanding both cubes. All three terms are nonnegative.

Let $D$ be the mean squared Euclidean distance between independent points with laws $\mu/a$ and $\nu/b$. By (1) and Jensen, $\int BC\ge ab/\sqrt D$. Since $\int B=\pi a$ and $\int C=\pi b$, Cauchy–Schwarz gives $\int B^2 C\ge(\int BC)^2/(\pi b)$, and similarly with the roles reversed. The last two terms of (2) therefore sum to at least $V/D$, with

$$
p_0=355/113>\pi,\qquad
V=\frac{3ab}{p_0}\big[a(r^3-r)+b(r^3-r^2)\big].
$$

This positive overlap term is the reason to retain the relative order.

## 3. The polynomial test

Use $P,q,E,G$ from [the discrete projection bound, Sections 3–5](ceiling.md), from the same file `upper.dat`. The calculations in `ordered.py` verify

$$
E\le E_0=15/10^9,\qquad G\le G_0=70803/100000.
$$

In the next formula evaluate $P$ on the centered, doubled coordinates $X,Y\in[-1,1]$. Put $W=\int P\,d(\mu+r\nu)$. We will obtain $W>0$. Then

$$
\int (B+rC)^3\ge 4W^3/G_0^2. \tag{3}
$$

For the normalization, take a unit normal $n=(n_1,n_2)$ and put $\ell=|n_1|+|n_2|$, $s=\min(|n_1|,|n_2|)/\ell$, $w=2u/\ell$. Test the line integrals against $g_s(w)/\ell^2$ on $|w|\le1$, zero elsewhere. The four sectors have $|d\theta|=\ell^2 ds$ and $du=\ell\,dw/2$ at fixed angle. The pairing is $4W$ by Fubini, since $g_s$ is even, and the integral of the positive part to power $3/2$ is $4G$. Hölder proves (3).

For the tangent estimates set

$$
w_0=1409/1000,\quad h=69/100,\quad U=12w_0^2/G_0^2,\quad L=V/(h^4 U).
$$

Use the tangent of $4W^3/G_0^2$ at $w_0$ and the tangent of $V/D$ at $h^2$. Combining with (2) gives

$$
p_0^2(a+r^3b)\ \ge\
U(W-LD)-8w_0^3/G_0^2+2V/h^2. \tag{4}
$$

## 4. Joint control of potential and distance

It remains to prove $W-LD\ge1.39268$. We give the full reduction to two one-variable tests, one for each coordinate. For one centered, doubled coordinate let the two marginal densities on $[-1,1]$ be $f,g$. They have masses $a,b$ and satisfy $f+g\le1$ by scaling the original marginal bound. Let $m_f,m_g$ be their respective normalized means. By reflection arrange $m_f\ge m_g$. The polynomial $q$ is even.

Write $t=(m_f-m_g)/4\in[0,1/2]$ and $\eta=1/40$. The contribution of this coordinate to $D$ is

$$
D_x=\frac14\left(\int x^2 f/a+\int x^2 g/b\right)-m_f m_g/2 .
$$

The last term equals $[(m_f-m_g)^2-(m_f+m_g)^2]/8$. It is at most

$$
t(m_f-m_g)-2t^2-\eta(m_f+m_g)+2\eta^2
$$

by completing the square. Consequently $\int q(f+rg)-L D_x$ is at least

$$
a\alpha+b\beta+2L(t^2-\eta^2)+
\int_{-1}^1\min(0,F_t(x),J_t(x))\,dx, \tag{5}
$$

where $\alpha=3982/10000$, $\beta=4492/10000$ and

$$
F_t(x)=q(x)-\alpha-\frac L a(x^2/4+(t-\eta)x),\qquad
J_t(x)=rq(x)-\beta-\frac L b(x^2/4-(t+\eta)x).
$$

Indeed, pointwise $fF_t+gJ_t$ is at least the minimum because $f,g,1-f-g$ are nonnegative and sum to one. No assumption about independence of the two coordinates is made.

### Exact enclosure

Run `python ordered.py upper.dat`. Split the integral into its two signs and use the degree-24 Bernstein representation with eight bisections on each half. At each Bernstein index the minimum of the three control values gives a lower bound after Bernstein interpolation, since the minimum of affine functions is concave. Integration averages the resulting controls on each interval. The implementation floors the constant and linear-in-$t$ parts separately in units of $10^{-12}$, valid since $t\ge0$.

Evaluate (5) at $t=0,1/100,\ldots,1/2$. The integral in (5) is concave in $t$, so it dominates the chord between the endpoint lower bounds. The only interpolation correction needed for the entire expression is at most $L/(2\cdot100^2)$ from the positive quadratic. The certified lower bound for each coordinate is $0.696349862490$. Therefore

$$
W-LD\ge 2(0.696349862490)-(a+rb)E_0>1.39268.
$$

This also proves the positivity needed in (3). Substituting $1.39268$ in place of $W-LD$ makes the right side of (4) exceed the left by more than $0.00330$, checked rationally. This contradiction proves the claim.

The scope is important. Here 1.86 is a limit on this ordered continuous certificate model, even if the clock can be chosen freely. It is **not** an upper bound on $F(n)/n$.
