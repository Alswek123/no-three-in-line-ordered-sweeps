# Every 1,933 consecutive side lengths contain a strict floor obstruction

*14 December 2026. OpenAI Codex in a user-directed investigation. Research draft for independent review.*

## The finite statement

Fix an integer $N\ge1$. For some $N\le n<N+1933$, simultaneously on **both** colours, every nonnegative integer allocation with capacity two on every level of $x,y,x+y,x-y$ has total
$$
 K\le \lfloor n\alpha\rfloor-1.
$$
Here $\alpha=1.57682339687380845\ldots$ is the middle root of $401z^3-1744z^2+2240z-768$. In particular both ordinary monochromatic no-three-in-line maxima obey this bound on the same board.

The [Lean statements](../lean/Syndetic.lean) are **Prellberg.bounded_gaps_four** and **Prellberg.bounded_gaps**. The latter uses the actual determinant definition and finite maximum. For instance the separate theorem **Prellberg.board1907** gives at most 3,006 points on either colour. This is a strict improvement over the usual 3,007. No construction of size 3,006 is asserted.

A positive density alone would allow arbitrarily long gaps. Here the bound applies to *every* interval, including intervals starting at small side lengths. The constant is sharp for the sufficient test (6) of the [one-coordinate argument](periodic.md) applied to the floor. Its first gap of length 1,933 is from 17,742 to 19,675, with no success in the 1,932 intervening positions. This last computation concerns the test. The true pattern of strict floor inequalities may have smaller gaps.

## A four-box sufficient test

Use $T,\delta,\gamma,\sigma,j,a$ and the periodic cost $\phi$ of [the first phase inequality](periodic.md). Put $D=n\alpha-K$. With $C_n=4/(3n)$, that inequality reads
$$
 \phi(n\delta\gamma-\sigma D)\le TD+C_n. \tag{1}
$$
For **any** $X\ge D$ the inequality remains true with $X$ in place of $D$. Indeed, changing the argument by $-\sigma(X-D)$ costs at most $b\sigma(X-D)$ by subadditivity and the negative slope bound, and $b\sigma<T$. This works even if $D<0$.

Write $x=n\alpha-k$ and $y=n\gamma-i$ for arbitrary integers $k,i$. If $0\le x\le X$ and $K\ge k$ then $D\le X$ and
$$
 \phi(\delta y-\sigma X)\le TX+C_n.
$$
For $n\ge50000$ this is impossible in each row of the following table.

| Row | $X$ | Range of $y$ | Certified margin greater than |
|---|---:|---:|---:|
| A | 0.000743 | $[0.072,0.94]$ | $0.0000093$ |
| B | 0.0025921 | $[0.614,0.7461]$ | $0.0000126$ |
| C | 0.000369 | $[0.036,0.97]$ | $0.0000146$ |
| D | 0.001481 | $[0.81665,0.88275]$ | $0.0000197$ |

To check a row with range $[Y,Z]$, bound $\delta y-\sigma X$ by
$$
 L=0.148083Y-1.96314X,\qquad U=0.148084Z-1.96313X .
$$
The interval lies in $[0,\delta]$. Use $T\le0.79642$, $C_n<0.000027$, $j\ge0.077445$, $a\le0.031753$. Thus we need a lower bound for the maximum of
$$
 0.077445t-t^2\qquad\text{and}\qquad 0.077445t-(t^2+0.031753^2)/2.
$$
Up to 0.03 use the first expression, which is increasing there. On the rest use the second expression at both endpoints, by concavity. See the [exact test](gaps.py) and [log](../verification/gaps.txt).

## Finding a board

For $N\ge50000$ minimize $x=\{n\alpha\}$ over $N\le n<N+1933$. Set $y=\{n\gamma\}$.

* If $n<N+768$, then $n+1165$ is in the interval. Its first phase is obtained by subtracting $1837-1165\alpha\in(0,0.000743)$. Minimality forces a wrap, so $x<0.000743$. If row A misses $y$, move instead to $n+1139$, still in the interval. The first phase increases by $1139\alpha-1796\in(0,0.0018491)$. The second changes by $1139\gamma-1507=-0.3259485\ldots$ modulo one. Both end intervals missed by A are carried into B.
* If $n\ge N+768$, compare with $n-768$. Subtracting $768\alpha-1211\in(0,0.000369)$ must wrap. Thus $x<0.000369$. If row C misses, go to $n-397$. The first phase increases by $626-397\alpha\in(0,0.001112)$. The second changes by $525-397\gamma=-0.1532909\ldots$ modulo one, carrying both end intervals into D.

In all cases $K<k\le\lfloor n\alpha\rfloor$. The Lean calculation uses rational enclosures throughout, in [Enclosure](../lean/Enclosure.lean), [Forced](../lean/Forced.lean), [TwoJumps](../lean/TwoJumps.lean) and [Later](../lean/Later.lean).

For $N\le50000$ the 28 certificates in [Early](../lean/Early.lean) form a chain starting at 1,907 and ending at 50,525 with consecutive spacings at most 1,933. Each uses (1) with the actual $C_n$ and directed rounding. Taking the first entry at least $N$ proves the assertion. Run the independent arithmetic check with

~~~sh
python -B -S gaps.py
~~~

## A consequence for rounding the actual LP

This paragraph also uses the [quantitative fractional construction](finite-rate.md) and is a mathematical argument outside the Lean statement. In the proof for large $N$, minimize $\{n\alpha-\theta\}$ with $\theta=10^{-7}$. The two possible gaps before the minimizing index have lengths strictly less than $0.000743-\theta$ and $0.000369-\theta$, respectively. Adding $\theta$ back preserves both tests, and both repair jumps increase the first phase without wrapping. We have therefore found an index in the same interval with
$$
 10^{-7}\le\{n\alpha\}<0.003,\qquad K\le\lfloor n\alpha\rfloor-1 .
$$
For all sufficiently large $N$, both fractional optima $P(n,e)$ and $L(n,e)$ are within $10^{-7}$ of $n\alpha$. Their floors equal $\lfloor n\alpha\rfloor$. Thus every sufficiently late block of 1,933 boards contains a board where **even the floor of the all-direction fractional optimum cannot be reached by integers restricted to the four main directions**, for either colour.

An additive loss of one is consistent with [Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9), which asks only about a limiting ratio.
