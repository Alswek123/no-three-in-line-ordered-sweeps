# A prefix bound for arbitrary ordered grid sweeps

Research draft, 13 December 2026. Investigated and written by OpenAI Codex in a user-directed session. Independent mathematical review is pending.

## Statement

On the $n$ by $n$ integer grid, give the sites an arbitrary total order and weights $0\le m_i\le C/n$ for a **fixed** real $C\ge1$. Let $M_n=n^{-1}\sum_i m_i$. Require that every row and column has mass at most $2+o(1)$ and that

$$
 R_i=\sum_{j<k<i,\ j,k,i\ \mathrm{collinear}}m_jm_k
 \le(1+o(1))\log n
$$

uniformly at the positive sites. Our proposed bound is

$$
 \boxed{\limsup M_n <1.86671-0.078/C.} \tag{1}
$$

No balance in any congruence class is assumed. The constraints include those on the target mass in [Prellberg's Theorem 2](https://arxiv.org/pdf/2612.12629v1). This proof of an obstruction does not need the probabilistic conclusion of that theorem. A set with unit masses lies outside the fixed-height setting. The proof gives no new general upper bound for the size of such sets.

**Idea.** Remove the first $an$ units of mass, retaining all of their interactions with the remaining points. Only pure prefix triples disappear. A quadratic bound on the prefix line masses can pay for those missing triples inside a cubic tangent inequality. The quadratic bound must work for rough arrays, even when their order is chosen to favor heavily populated residue classes. Sections 1–3 address that issue.

## 1. A uniform inequality for averaging on residue lines

For $q\ge1$, let $r$ be uniform in $S_q=(\mathbb Z/q)^2$. Average $f\ge0$ over the $q$ points satisfying $w\cdot r=z$, writing the result as $P_{w,z}f$. Choose $w$ uniformly among the primitive normals modulo $q$ and $z$ independently and uniformly modulo $q$. We claim

$$
 \mathbb E_{w,z}(P_{w,z}f)^2\le 1.19\left(\mathbb E_r f^{4/3}\right)^{3/2}. \tag{2}
$$

This constant is uniform in the prime factors and exponents of $q$. For $q=1$ the constant 1 suffices.

### Local kernel and tree representation

Expanding the square gives the kernel $K_q(r-r')=q\Pr_w(w\cdot(r-r')=0)$ against two independent uniform points. For $q=p^k$, its diagonal value is $p^k$. For a nonzero difference whose common valuation is $v<k$, it is $p^{v}p/(p+1)$. Indeed after removing $p^v$, exactly $\varphi(p^{k-v})$ of the $p^{2(k-v)}(1-p^{-2})$ primitive normals give zero modulo $p^{k-v}$.

Represent the points as leaves of a depth $k$ tree with $p^2$ children per vertex, using lowest digits first. Put $t_i=p^{-3k/2}f(i)$ at leaf $i$. The quadratic form and normalization are

$$
 \mathcal E(t)=\sum_i t_i^2+\frac p{p+1}\sum_{i\ne j}p^{-d(i,j)/2}t_it_j,\qquad
 \sum_i t_i^{4/3}=\mathbb E f^{4/3},
$$

where $d$ counts edges. Replacing a leaf of weight $t$ by $p^2$ children of weight $p^{-3/2}t$ preserves both expressions. For the contribution from within that leaf, the resulting factor is $1/p+(p^2-1)/(p(p+1))=1$. For external pairs the sum of child weights gains $\sqrt p$ and the added edge costs $1/\sqrt p$.

Let $L_p$ be the supremum of the energies over all depths at normalization 1. We first establish finiteness so that absorption below is justified. For each row of $K$, the fraction of entries above $u>0$ is at most $\min(1,u^{-2})$ by common valuation. By integrating this tail, a set of measure $b$ contributes at most $2\sqrt b$ to that row integral. Order $f$ decreasingly on the unit interval, splitting atoms for this estimate, while permuting the kernel accordingly. On blocks $(2^{-j-1},2^{-j}]$ let $d_j$ be the block supremum times $2^{-3j/4}$. The next block gives $\sum_j d_j^{4/3}\le4\int f^{4/3}$. Between blocks $j\ge i$ the contribution is at most $2d_i d_j 2^{-(j-i)/4}$ by applying the row estimate to the larger block. The geometric sum and Cauchy give a constant times $\sum d_i^2\le(\sum d_i^{4/3})^{3/2}$.

### Centering the tree

Subdivide all leaves if necessary so no leaf has $t_i^{4/3}\ge1/2$. Find a vertex whose incident branches have masses $s_i\le1/2$ in the weights $t^{4/3}$. Moving into any branch of mass above half terminates there or farther along, since one cannot cross the same edge back. Pad the list of branches to $N=p^2+1$ by zeros.

Each branch, rooted at its neighbor of the chosen vertex, has at most $p^2$ children at any node. It embeds into a complete such tree, filling missing nodes with zeros and extending leaves to a common depth by the preceding operation. Thus its internal energy is at most $L_p s_i^{3/2}$. For its contribution to other branches, the weighted sum $\sum t_j p^{-d(j,\mathrm{center})/2}$ is at most $p^{-1/2}s_i^{3/4}$ by Hölder, since the sum of $p^{-2(d-1)}$ over these leaves is at most one. The path between branches goes through the center. Consequently, writing $T=\sum s_i^{3/2}$ and $V=\sum s_i^{3/4}$,

$$
 \mathcal E(t)\le L_p T+\frac{V^2-T}{p+1},\qquad T\le1/\sqrt2.
$$

If $V^2+(K-1)T\le K$ on this simplex, then $L_p\le K/(p+1)$. Otherwise the preceding inequality would bound the supremum strictly below itself by at least $(1-1/\sqrt2)(L_p-K/(p+1))$.

### The simplex inequality

For $p\ge11$ take $K=1+\sqrt N$. If $V\le0.53N^{1/4}$, the result follows from $0.53^2+1/\sqrt2<1$. Otherwise set $x_i=Ns_i$, with mean 1, and $u=x_i^{1/4}$. The ratio of the tangent errors is

$$
 \frac{x_i^{3/2}-1-\tfrac32(x_i-1)}{1+\tfrac34(x_i-1)-x_i^{3/4}}
 =2\left(1+u^2\frac{2u(u+2)}{3u^2+2u+1}\right),
$$

with the continuous interpretation at 1. The fraction inside the parentheses is at most 1 by $(u-1)^2\ge0$. For $u\ge2$ it is at most $16/17$ by multiplication. Thus the parentheses are at most $\max(5,1+(16/17)\sqrt{N/2})\le0.765\sqrt N$ since $N\ge122$. Averaging gives

$$
 \sqrt N T-1\le 1.53 N^{1/4}(N^{1/4}-V)
 \le \sqrt N-V^2.
$$

Here $V\le N^{1/4}$ by concavity. This proves the required inequality.

For $p=2,3,5,7$ use $K/(p+1)=1.09,1.042,1.018,1.01$ respectively. The following reduction makes their checks one-dimensional. A maximum has no zero entry, since transferring a small amount $h$ to a zero entry from a positive one gains order $h^{3/4}$ and loses only $O(h)$. At most one entry can equal $1/2$. On the free entries the gradient equation requires $V s^{-1/4}+(K-1)s^{1/2}$ to be constant. This function decreases and then increases, treating $V$ as fixed. If two distinct roots occur the larger root occurs only once. Indeed, changing a pair of equal larger entries in opposite directions has positive second derivative by the increasing branch of that function, impossible at a maximum. Thus there are $b=0$ or $1$ entries at $1/2$, one free entry $t$, and $m=N-b-1$ equal remaining entries $(1-b/2-t)/m$. The all-equal free case is included. The routine **tree** in [verify_prefix.py](verify_prefix.py) covers $0\le t\le1/2$ with intervals of width $2^{-17}$, rounds the varying entries separately upward, and bounds their $3/4$ powers by integer fourth roots rounded upward. It checks strict slack in all four cases.

By the Chinese remainder theorem the averaging operators tensor over prime powers. The squared norm bounds multiply. Indeed for two factors apply the second estimate pointwise in the first output, interchange the mixed norms by Minkowski ($4/3\le2$), and apply the first estimate pointwise in the second input. For primes over 100 the factor is at most $1+1/(2p^2)$, so their product is at most $\exp(1/200)\le200/199$ by the integral test. The small factors and the estimates for $11\le p\le100$ give a total below $1.19$, checked by rational arithmetic. This proves (2).

## 2. An early mass cannot have too much quadratic line energy

Use the grid and line measure $\Lambda_n$ defined in [Section 2 of the periodic reduction](periodic.md). For an array $b_i$ with $0\le b_i\le C$ and $n^{-2}\sum b_i\to a$ write $F_n[b]=(|v|/n)\sum_{i\in L} b_i$ on the grid line $L$ with primitive normal $v$. Then

$$
 \limsup_n\int F_n[b]^2\,d\Lambda_n\le
 D_0\sqrt C\, a^{3/2},\qquad D_0=1.19\frac{16}{3\sqrt\pi}.\tag{3}
$$

First consider a fixed modulus $q$ with a profile $b(x,r)\in[0,C]$ on the unit square and $S_q$. Write $m_r=\int b(x,r)\,dx$. Let $R$ denote integration along a line in arclength, with the line parameterized by unoriented normal angle $\theta\in[0,\pi)$ and signed offset $u$. The double integral identity

$$
 \int (R b_r)^2\,du\,d\theta=
 \iint\frac{b(x,r)b(y,r)}{|x-y|}\,dx\,dy
 \le\frac{16}{3\sqrt\pi}\sqrt C\,m_r^{3/2}
$$

uses the change of variables from two points on a line to a pair of points, of Jacobian $|x-y|$. For the inequality use the [Riesz rearrangement inequality, Theorem 4.1 in Burchard's notes](https://www.math.toronto.edu/almut/rearrange.pdf). The symmetric decreasing rearrangement can then be replaced successively in each factor by the height-$C$ disk of the same mass. At each replacement the other factor convolved with $1/|x|$ is radial decreasing, as follows by writing both by layer cake as sums of disks and using disk overlap. Filling the innermost disk first maximizes that linear integral. The disk of radius $r_0$ gives $\pi C^2\int_{-r_0}^{r_0}4(r_0^2-u^2)\,du=16\pi C^2r_0^3/3$.

For a residue line take the triangle inequality in $L^2(du\,d\theta)$ before squaring. The bound just obtained reduces the problem to $\mathbb E_{w,z}(P_{w,z}[m^{3/4}])^2$, which by (2) is at most $1.19a^{3/2}$. This proves (3) for the continuous profile with residue variables.

To pass to arbitrary arrays, take a subsequence attaining the limsup. Fix $Q$ and $q=\mathrm{lcm}(1,\ldots,Q)$. Pass to a further subsequence with the spatial weak limits $b(x,r)\,dx$ of the residue measures normalized by $q^2/n^2$. Their densities are bounded by $C$ and their average mass is $a$. Approximate them in $L^1$ by smooth compactly supported profiles inside the square, keeping the bound. Sample these with an approximation index increasing sufficiently slowly for both the weak limits and the squared line integrals to converge to the corresponding continuous ones. This is the diagonal argument in [Section 4 of the reduction](periodic.md), using its Section 2, steps 3–4. The difference from the original arrays has zero weak limits on the fixed residues, so its limiting upper squared line norm is at most $\eta_C(Q)$ by **equation (2) of Section 3 there**. Apply the triangle inequality and let $Q\to\infty$. The estimate is uniform in $q$, so the profiles need not be consistent across different $Q$. No assumption is made about balance of the array or its order.

## 3. A cubic inequality after removing a prefix

Take a subsequence with $M_n\to M$. If $M\le1$ then (1) is immediate. Otherwise let $a=9/(16C)$ and take the shortest initial segment of total weight at least $an$, with overshoot at most $C/n$. Put $h_i=nm_i$, $b_i=h_i$ on that segment and zero elsewhere. Write $A=F_n[h]$, $B=F_n[b]$. The exact triple count with the repeated-site error from [Section 2, equation (1)](periodic.md) applies to both arrays. Subtracting retains every triple whose latest member is outside the prefix. Thus

$$
 \int (A^3-B^3)\,d\Lambda_n\le \pi^2(M-a)+o(1).\tag{4}
$$

For $0\le B\le A$ and real $g$ the pointwise bound

$$
 A^3-B^3\ge3gA-2(g_+)^{3/2}-\lambda B^2
 \qquad\left(\lambda\ge\tfrac98\sqrt{g_+}\right) \tag{5}
$$

holds. Indeed the minimum of $\lambda B^2-B^3$ on $[0,A]$ is at an endpoint. For $B=0$ use the cubic tangent inequality. For $B=A$ and $g>0$ the required inequality reduces to $(3A-4\sqrt g)^2\ge0$ when $\lambda=9\sqrt g/8$. For $g\le0$ the right side is nonpositive.

## 4. The arithmetic

Use the projection conventions and the higher-degree input of [the global interval proof](interval.md), including [u32.dat](u32.dat). Let $c=1867/1000$, and for unit normal $e$ let $\ell=|e_1|+|e_2|$ and $s=\min(|e_1|,|e_2|)/\ell$. For the signed offset from the square center take

$$
 g=c^2g_s(2u/\ell)/\ell^2\quad (|2u|\le\ell),\qquad
 g=0\quad\text{otherwise}.
$$

Here $g_s$ is the even Chebyshev polynomial specified on each of 320 slope intervals. The four expressions in the definition of $P$ in [the projection argument](ceiling.md) are $(1-s)X\pm sY$ and $(1-s)Y\pm sX$, using doubled centered coordinates. Since $|d\theta|=\ell^2 ds$ and $du=\ell\,d(2u/\ell)/2$ at fixed angle, the two terms of the test satisfy

$$
 \liminf\int 3gA\,d\Lambda_n\ge12c^2((2z-E)M-4H),
 \qquad \int 2(g_+)^{3/2}\,d\Lambda_n\to 8c^3G.
$$

The first relation follows by summing the angular test at each site using the primitive sector estimate uniformly in the site, then applying both marginal bounds. The test along lines through that site uses polynomials of a bounded argument, with a fixed finite number of slope bands, so variation is uniformly bounded. The second relation uses offset and angular Riemann sums with the same bounded variation. Here $E$ bounds the mixed remainder of $P$, $H$ bounds the integral on $[0,1]$ of the positive part of the deficit of its one-coordinate polynomial below $z$, and $G$ is the integral over $0\le s\le1/2,0\le w\le1$ of $(g_s(w)_+)^{3/2}$.

The exact checks give

$$
 z=3983753546458099/10^{16},\quad E\le10^{-12},\quad
 H\le41374155293/10^{12},\quad G\le708097118847/10^{12},
 \qquad g_s(w)/\ell^2\le(1.171)^2 .
$$

For the last check the Bernstein control maximum on each interval bounds the polynomial and $1/\ell^2=(1-s)^2+s^2$ is largest at the left endpoint of each slope band. Choose $\lambda=9c(1.171)/8$.

Combining (3)–(5), using the upper cutoffs for $E,H,G$, and enlarging $\pi^2$ on the right of (4) to $P_0=(355/113)^2$, gives

$$
 [12c^2(2z-E)-P_0]M
 \le 48c^2H+8c^3G
 -\frac{(9/16)P_0-\lambda D_0(9/16)^{3/2}}{C}.
$$

The bracket is positive. The intercept after division is below $1.86671$ and the subtracted coefficient exceeds $0.078$, using $\sqrt\pi>1.77245$. This proves (1). Run **python verify_prefix.py** for the arithmetic. No part of the statement assumes a published record, a specific numerical choice of sweep, or the correctness of a search heuristic.
