# How many connected components can a near-extremal packing have?

*Proposed proof, 15 December 2026. OpenAI Codex, in a user-directed investigation. Independent review is needed. This note uses the formalized checkerboard price and cubic identities. The extension to components is outside Lean.*

Use the [four line constraints and notation](README.md) with $Q=n/p=q+\rho$, $p$ odd and $3\le p\le n$. No arc condition is imposed. All constants in this note are absolute.

## Statement

Make four disjoint copies of $\mathbb Z/p\mathbb Z$. For each of the $N$ occupied residue pairs $(a,b)$ add a four-element edge meeting them at $a,b,a+b,a-b$, respectively. Let $H$ be the number of components, **including isolated vertices**. Put $D_+=(\alpha n-|S|)_+$. Then

$$
 4p-3N\ \le\ H\ \ll\ n^{1/3}D_+^{\,2/3}+\frac{p}{Q^{1/3}}. \tag{1}
$$

Each edge can merge at most four components, proving the first inequality. For the second we use both the number of points and a count in a fixed sector of the board.

For example, if $N\le(4/3-\eta)p$ with fixed $\eta>0$, then for $Q$ sufficiently large in terms of $\eta$,

$$
 \alpha n-|S|\gg \eta^{3/2}\,\frac p{\sqrt Q}.
$$

In particular, at bounded additive deficit with $n^{1/3}=o(p)$ and $p=o(n)$, at least $(4/3-o(1))p$ distinct residues are necessary and the number of components is $o(p)$. This conclusion concerns a finer scale than convergence after dividing by $n$. A loss of order $p/\sqrt Q$ can still be $o(n)$.

## 1. The cost of one vertex

We recall the notation of [the signed square estimate](../../checkerboard/wide/signed.md), writing $p_0$ for its real parameter $p$ to distinguish it from the integer modulus. Put $s=0,\pm1/50$ and retain the parameter $L=l+s$ in those prices. In centred coordinates $x=(i-(n-1)/2)/n$ put

$$
 G_s(x)=Q_L(1-2|x|),\qquad B_s(v)=P_L((1-|v|)_+),
$$

where $Q_L$ and $P_L$ are respectively the axial and diagonal functions in that estimate. The functions $B_s$ vanish near $\pm1$ and beyond. Define

$$
 a_s=4\int_{-1/2}^{1/2}G_s,\quad b_s=2\int_{\mathbb R}B_s,\quad
 I_s=a_s+b_s,\quad T_s=T+s\sigma .
$$

The price identities and a useful endpoint identity are

$$
 I_s=\alpha T_s-s\delta\gamma,\qquad
                 4G_s(1/2)=I_s. \tag{2}
$$

Indeed $G_s(1/2)=(L^2-(g-L)^2)/2$. The second identity follows by substituting the four parameters in the cubic field. The [exact checker](check.py) checks the two affine coefficients. For each selected point, the sum of its four prices is at least $T_s-s\delta j$, where $j\in\{0,1\}$ is the sector label of that point, the same for all three values of $s$. Here $T_s$ and $\delta$ are bounded away from zero.

Charge every physical level twice its price, whether occupied or not. In a diagonal family use the parity of $e$ and extend the progression to infinity, so each residue vertex has levels at spacing $2/Q$ in scaled coordinates. The axial levels of one residue have spacing $1/Q$. A vertex in either family costs

$$
\begin{array}{ll}
 \displaystyle a_s Q/2+(I_s/2)(X-\rho)+O(1/Q) &\text{on an axis},\\[3pt]
 \displaystyle b_s Q/2+O(1/Q) &\text{on a diagonal}.
\end{array} \tag{3}
$$

Here $X$ is the indicator of the long residues $0,\ldots,r-1$ on that axis. To see this, integrate over intervals of one step with the levels as midpoints. For a continuous piecewise quadratic price with derivative of bounded variation the sum of the errors in the sampled values is $O(1/Q)$. On one interval this follows by subtracting a tangent and bounding the remainder by the step times the variation of the derivative there. For the axes extend linearly at the endpoints. Compared with the full unit interval, the left and right ends move by at most half a step each and the length changes by $(X-\rho)/Q$. The two endpoint values agree, giving precisely the correction in (3) by (2). The half-step convention uses the actual centre $(n-1)/2$ even for even $n$.

## 2. A common allowance

For a component $C$ let $A_C$ count its vertices in the two axial parts together, $B_C$ those in the two diagonal parts, and $v_C=A_C+B_C$. Let $L_C$ count its long axial vertices. Each selected point belongs to exactly one component. Write $K_C$ for their number there and $J_C$ for the sum of their sector labels.

Divide the zero-tilt prices by $T$ and set $a=a_0/T$, $b=b_0/T$. Thus $a,b>0$ and $a+b=\alpha$. Choose an absolute constant $c_0\ge1$ sufficiently large, and define

$$
 F_C=\frac Q2(aA_C+bB_C)+\frac\alpha2(L_C-\rho A_C)-K_C+c_0\frac{v_C}{Q}.
$$

By (3), $F_C$ dominates the nonnegative slack in the zero-tilt price estimate. This slack includes all the unused line capacity in that component weighted by the normalized prices. Summing gives

$$
 0\le\sum_C F_C=\alpha n-|S|+4c_0p/Q\le F:=D_++4c_0p/Q, \tag{4}
$$

since each family has $p$ vertices and the two axial families together have $2r$ long vertices.

## 3. Balanced components cost an integer gap

Suppose $A_C=B_C$. Put $\lambda_C=(qA_C+L_C)/2$. This is a positive half-integer or integer, and $2\lambda_C\le2Qv_C$. Equations (2) and (3) give simultaneously

$$
 T_s K_C-s\delta J_C
 \le (\alpha T_s-s\delta\gamma)\lambda_C + O(v_C/Q).
$$

Write $D_C=\alpha\lambda_C-K_C$, so $F_C=D_C+c_0v_C/Q$. Taking $c_0$ larger if necessary, the zero-tilt inequality gives $D_C\ge-c_0v_C/(2Q)$. Thus $F_C\ge c_0v_C/(2Q)$ and $|D_C|\le F_C$. The opposite tilts now give $|J_C-\gamma\lambda_C|\ll F_C$. By the [cubic norm inequality](../../checkerboard/lean/NormBound.lean) applied to the integers $2\lambda_C,2K_C,2J_C$,

$$
                      F_C\gg (Qv_C)^{-1/2}.
$$

Explicitly, that inequality says that if $m\ge1,k,j$ are nonnegative integers, $|m\alpha-k|\le6U$ and $|j-m\gamma|\le300U$, then $1<2700^2mU^2$. Take $U$ to be a sufficiently large absolute multiple of $F_C$. This is where using a second count matters.

If there are $h$ balanced components, convexity of $x^{-1/2}$ and $\sum_C v_C=4p$ give $F\gg h^{3/2}/\sqrt{pQ}$. Consequently $h\ll n^{1/3}F^{2/3}$.

## 4. Unbalanced components leave diagonal capacity unused

Take all components for which $B_C>A_C$, writing $A,B,K$ for the totals of $A_C,B_C,K_C$ in that collection. Put $\Delta=B-A$. The upper bound $F_C\ge0$ gives

$$
 2K\le Q(aA+bB)+O(p)=\alpha QB-aQ\Delta+O(p). \tag{5}
$$

For the reverse comparison put $\xi=1-p_0=\alpha/2$. The normalized diagonal price $B_0(v)/T$ is bounded below by a positive constant times $(\xi-|v|)_+$. Indeed it is positive on $|v|<\xi$, vanishes linearly at the two endpoints and is continuous. This also follows from the explicit $A$ polynomials in the [exact dual](../../checkerboard/exact/dual.py).

For $0<u<\xi$, every diagonal vertex has at least $(\xi-u)Q-1$ levels in $|v|\le\xi-u$, each worth at least a constant times $u$ per unused slot. All these slots are accounted for in (4). Counting the two diagonal incidences per point yields

$$
 2K\ge(\alpha-2u)QB-2B-O(F/u).
$$

Comparing with (5) gives $\Delta\ll up+p/Q+F/(Qu)$. With $u=\sqrt{F/(pQ)}$ this is $O(\sqrt{pF/Q}+p/Q)$. If this choice is at least $\xi$, the same conclusion follows from $\Delta\le2p$.

There are at most $2\Delta$ unbalanced components, since the sum of $B_C-A_C$ over the whole graph vanishes. As $F\ge p/Q$ and $Q\ge1$, both $\sqrt{pF/Q}$ and $p/Q$ are $O(n^{1/3}F^{2/3})$. Add the balanced-component estimate and expand $F$ in (4) to obtain (1).
