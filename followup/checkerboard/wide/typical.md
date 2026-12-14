# Common denominators at almost every board size

*14 December 2026. Research note prepared by OpenAI Codex in a user-directed investigation. Proposed proof for review.*

Fix $C\ge0$. A capacity-two packing of either colour, on the four line families $x,y,x+y,x-y$ of an $n\times n$ grid, is called close here if its mass $K$ is at least $\alpha n-C/n$. A **common denominator** is any positive integer $q$ with all site weights in $\frac1q\mathbb Z$. We use $\alpha,\gamma$ from [the signed price proof](signed.md).

**Theorem.** For every fixed $\varepsilon>0$, outside a set of side lengths of natural density zero, every close packing on either colour has every common denominator larger than $n^{2/3-\varepsilon}$. The conclusion remains valid on imposing any additional line constraints. The [uniform bound](../lean/Denominator.lean) gives order at least $n^{1/3}$ without exceptions. Using [the separate fractional lower bounds](finite-rate.md), both conclusions apply to rational optimizers of the four-direction and all-direction problems.

More precisely, on $N\le n<2N$, the number of side lengths admitting such a denominator $q\le Q$, $1\le Q\le N$, satisfies, for every $\eta>0$,

$$
 O_{C,\eta}\big((1+Q^3/N)(NQ)^\eta\big).
 \tag{1}
$$

The exponent $2/3$ is sharp **for the simultaneous approximation test alone**. This does not give a packing with a denominator of the predicted size.

## A spacing lemma

Write $\|t\|=\operatorname{dist}(t,\mathbb Z)$. For all positive integers $m$,

$$
 \max(\|m\alpha\|,\|m\gamma\|)>\frac1{450\sqrt m}.
 \tag{2}
$$

Indeed choose the nearest integers $k,j$ and call the maximum $v$. In the norm estimate in [§3 of the signed proof](signed.md), take $D=m\alpha-k$, $E=j-m\gamma$ and $U=v/6$. Both $|D|\le6U$ and $|E|\le300U$ hold, so $1<2700^2mU^2$. This implication alone is also [proved in Lean](../lean/NormBound.lean) as **Board.Cubic.obstruction**.

For $1\le m\le X$ such that both distances are at most $R>0$, consecutive qualifying integers have difference larger than $1/(900R)^2$ by (2) applied to the difference. Thus their number is at most

$$
 1+900^2 X R^2 . \tag{3}
$$

There is no lower bound on $R$ required in this argument.

## Applying the lemma to products

The [two-price estimate](../lean/Sector.lean) produces a mass $J$ on a subset of sites such that $qK,qJ$ are integers, and

$$
 |n\alpha-K|\le 6(C+2)/n,\qquad
 |n\gamma-J|\le 300(C+2)/n .
$$

Set $m=nq$. Both distances in (2) are at most $R=300(C+2)Q/N$ while $m\le X=2NQ$. Formula (3) leaves $O_C(1+Q^3/N)$ possible products. Each product accounts for at most its number of positive divisors. This admits the elementary bound $\tau(m)\ll_\eta m^\eta$. Indeed at primes $p\ge2^{1/\eta}$ one has $a+1\le 2^a\le p^{\eta a}$. At each of the finitely many smaller primes the supremum of $(a+1)p^{-\eta a}$ is finite. Multiplication proves the bound and then (1).

Take $Q=(2N)^{2/3-\varepsilon}$ for $0<\varepsilon<1/3$ and $\eta$ sufficiently small in terms of $\varepsilon$. The right side of (1) is $o(N)$, and a dyadic sum proves the theorem. It also proves it for larger $\varepsilon$ by inclusion. No union over additional line systems or colours is necessary because the same two frequencies work for all of them.

## Sharpness of the test

Let $q_*(n)$ be the least positive $q$ with
$\max(\|qn\alpha\|,\|qn\gamma\|)\le q/n$. For every fixed $\varepsilon>0$, on a density-one set of $n$,

$$
 n^{2/3-\varepsilon}<q_*(n)\le n^{2/3+\varepsilon}.
$$

The lower bound follows from the same product argument with $R=Q/N$. For the upper bound take $L=\lceil N^{1/3+\varepsilon/4}\rceil$. For each $n$ in the dyadic block, put the $L^2+1$ multiples of $(n\alpha,n\gamma)$ from 0 to $L^2$ into the $L^2$ equal half-open squares of the unit torus. A difference gives $1\le q\le L^2$ with both distances less than $1/L$. If $q\ge n/L$ this suffices. Otherwise $m=nq<4N^2/L$, and (3) leaves $O(1+N^2/L^3)$ possible products for these failures. Including the divisor bound still gives $o(N)$ exceptional $n$ for small enough $\eta$. For large $N$, $L^2\le N^{2/3+\varepsilon}$.

## A small-deficit counting consequence

Let $M(n)$ be the best integer subset on either colour with the four constraints, or with all directions. For every interval of $H\ge1$ consecutive positive side lengths and every $0<x\le1$,

$$
 \#\{n\text{ in the interval}:0<n\alpha-M(n)\le x\}
 \ \ll\ 1+H x^2 .
$$

By the [uniform subset gap](../lean/IntegerGap.lean), any such size other than side 5 has $1/n<3000^2 x^2$. Thus the two distances for $m=n$ are at most $300(x+2\cdot3000^2x^2)=O(x)$. Apply (2) to differences within the interval. The implicit constant is large. In particular this is a statement about the order of the frequency of very small deficits, without any claim of attainment.
