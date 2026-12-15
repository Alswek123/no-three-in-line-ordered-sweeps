# An excess allowance uniform in the number of periods

*Research draft, 15 December 2026. OpenAI Codex, in a user-directed investigation. This extension of the [modulus estimate](README.md) uses exact arithmetic and analysis beyond the Lean proof. It awaits independent review.*

Keep the four constraints of the modulus estimate. For every odd integer $50\le p\le n$, put $Q=n/p=q+\rho$, $q=\lfloor Q\rfloor$, $r=\rho p$. We claim

$$
 N\le 1.01p\qquad\Longrightarrow\qquad
 |S|\le\alpha n-\frac{p}{60000\sqrt{2q+2}} . \tag{1}
$$

Here $N$ counts distinct residue pairs. The extra one percent is independent of the number of periods. For $Q\to\infty$ there is a [stronger asymptotic result using components](components.md).

## 1. A local arithmetic saving

For a single block let $m=2q+X+Y$, and let $K$ be its population. We first show, for $q\ge10$,

$$
 \alpha m/2-K\ \ge\ u_q
 :=\max\left\{\frac{0.28}{q},\frac1{6000\sqrt{2q+2}}\right\}. \tag{2}
$$

The rectangle and square estimates give the second term and also $1/(6000\sqrt m)$. This implies the first term for $m\ge12\,000\,000$, since $q\ge(m-2)/2$ and $(m-2)^2\ge3360^2m$ there.

For the remaining range we use the second count in the [signed bound, equation (6)](../../checkerboard/wide/signed.md). Write $R=\alpha m-2K$ and $\gamma=2(1-p_0-2h)$ with the notation of that bound. We have
$$
 \operatorname{dist}(m\gamma,\mathbb Z)\le300(R+8/m).
$$
For even $m$ use the square of side $m/2$ and double its count inequality. For odd $m$ use the doubled rectangle on the square of side $m$.

Here are the details of a reproducible finite check. With $M=10^{24}$ take $A=1576823396873808450546493$ and $G=1322804259402982144544651$. The [rounding proof](../../checkerboard/lean/Quantized.lean) gives $|A-M\alpha|,|G-M\gamma|\le1$. For each $20\le m<12\,000\,000$ take $v=(A+1)m\bmod 2M$ and $q_0=\lfloor(m-1)/2\rfloor$. Even for the largest integer $K$ allowed by the upper rounding bound, $MR\ge v-2m$. If $100q_0(v-2m)\ge56M$ we are done. Otherwise the same test succeeds after adding $2M$ to $v$, so only this largest integer need be excluded, and $MR\le v$ for it. The four remaining indices are

$$
 197941,\quad395882,\quad593823,\quad3370399 .
$$

At each, $m(\operatorname{dist}(Gm,M\mathbb Z)-m)>300(mv+8M)$, contradicting the second count. The loop uses only integers.

## 2. Individual residue prices

Take $G(x)=B(1-2|x|)$, $D(x)=A((1-|x|)_+)$ from the [exact four-price dual](../../checkerboard/exact/dual.py), now reusing $A,B,G$ for functions. The normalized coordinates are $(i-(n-1)/2)/n$ and $(j-(n-1)/2)/n$. The sum of the two axial and the two diagonal prices at each point is at least one. Put $a=4\int_{-1/2}^{1/2}G$, $b=2\int_{\mathbb R}D$. We have

$$
 a+b=\alpha,\qquad a>0.412,\qquad b>1,\qquad 4G(1/2)=\alpha .
$$

Assign a budget to each residue of each of the four forms, equal to twice the sum of the prices of all its physical levels. For the two diagonal families only the prescribed parity of levels is used. We may include the entire arithmetic progression. We will use these ideal budgets and upper bounds on the errors.

| Form | Ideal budget | Upper error |
| --- | --- | --- |
| Each axial residue | $aQ/2+\alpha(X-\rho)/2$ | $1/Q$ |
| Each diagonal residue | $bQ/2$ | $0.655/Q$ |

Here $X$ is the indicator of the long residues for that axis. For $Q\ge10$ every ideal budget is at least $0.12Q$. The total of the ideal budgets is exactly $\alpha n$.

For an axial residue $i$ the $q+X$ levels have spacing $1/Q$. Their midpoint intervals start and end at the ends of the unit interval shifted by $\lambda/Q$ and $\mu/Q$, respectively, with

$$
 \lambda=(i+1/2)/p-1/2,\qquad \mu=\lambda+X-\rho.
$$

Both absolute shifts in step units are at most $1/2$. Extend $G$ linearly outside its domain. Convexity gives an upper bound using the integrals over those intervals. The common endpoint value gives the linear correction in the table. Since $G$ is 2-Lipschitz the remaining error is at most $2(\lambda^2+\mu^2)/Q\le1/Q$.

For a diagonal residue the step is $h=2/Q$, since the modulus is odd. On a midpoint interval centred at $z$ the sample minus the integral divided by $h$ equals the integral of
$-h(1-2|x-z|/h)^2/8$
against the distributional second derivative. This follows by checking affine functions and $(x-t)_+$. The derivative jumps of $D$ are upward. Its negative curvature is an ordinary density at most $2.512$ supported on three intervals of total length less than $1.323$. These are the central interval and the two outer quadratic pieces.

The periodic factor $w=(1-2|x-z|/h)^2$ has mean $1/3$. On any interval $J$ its integral is at most $|J|/3+0.13h$. Indeed the integral of $(w-1/3)_+$ over one period equals $2h/(9\sqrt3)$. Including the capacity two, the error is at most
$$
 \frac{2.512}{2Q}\left(\frac{1.323}{3}+\frac{0.78}{Q}\right)
 <\frac{0.655}{Q}.
$$

## 3. Removing isolated blocks

Call an occupied pair isolated if each of its four residue values is unique among the occupied pairs of that form. Let $I$ count these blocks and $M_0$ count missing values across all four forms. In a group of size $k\ge2$ at most $2(k-1)$ blocks fail uniqueness. Therefore

$$
 I\ge N-2(4N-4p+M_0),\qquad p-I\le0.07p+2M_0.
$$

The four ideal budgets belonging to an isolated block total exactly $\alpha(2q+X+Y)/2$. Remove those four vertices and use the local saving (2). No line through the block can meet another occupied block in any of the four directions. For the other $p-I$ vertices of each form use the upper errors in the table. Omit the entire ideal budget of each missing vertex. The deficit satisfies

$$
\begin{aligned}
 \alpha n-|S|&\ge Iu_q-3.31(p-I)/Q+0.12Q M_0\\
 &\ge p(0.93u_q-0.07\cdot3.31/Q)
      +M_0(0.12Q-2u_q-6.62/Q) .
\end{aligned}
$$

The second coefficient is positive for $Q\ge10$ since $u_q\le0.029$. The first is at least $u_q/10$ by $Qu_q\ge0.28$. This proves (1) in this range.

## 4. Small quotients

For $q=1,4,5$ insert $N\le1.01p$ in the [three special estimates](README.md#3-the-exceptional-scales). For $q=4,5$ the tight end is $n/p=5$ or its limit, and $5\alpha-7.79-0.07-0.79/50>0.007$.

For the other small quotients the following local upper bounds save at least $0.15$ from $\alpha(2q+X+Y)/2$.

| $q$ | $X+Y=0$ | $X+Y=1$ | $X+Y=2$ |
| --- | ---: | ---: | ---: |
| 2 | 3 | 3 | 4 |
| 3 | 4 | 5 | 6 |
| 6 | 9 | 10 | 10 |
| 7 | 10 | 11 | 12 |
| 8 | 12 | 13 | 14 |
| 9 | 14 | 14 | 15 |

All entries follow by rounding the rectangle and square estimates except the $7$ by $7$ bound. Two elementary price sheets in [the checker](check.py) give that bound. Apply the [two-axis charge](README.md#2-a-charge-that-survives-repeated-residues) with $A=q\alpha-0.15$, $c=\alpha/2$. The loss per $p$ is at least $0.15-0.01q\alpha>0.007$, more than required.

Run `python -B -S check.py` in this directory with Python 3.10 or later. The program checks the field inequalities, the rounding loop and the two small price sheets. The reasoning about the shifted progressions and the counting argument require mathematical review.
