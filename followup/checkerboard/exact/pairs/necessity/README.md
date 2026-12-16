# How a dual price forces the corner

[Two-interval theorem](../Sharp.pdf) · [Lean statement](PairedWidth.lean) · [Equality case](PairedCorner.lean) · [Kernel replay](replay.txt)

*16 December 2026. This proof and its Lean implementation were developed by OpenAI Codex during a user-directed investigation.*

Let $X,Y$ be uniform on $[0,1]$ with any joint law, and let $H$ be the **sum** of the laws of $X+Y$ and $X-Y$. Write $u_+=\max(u,0)$. One family of prices works for every such coupling. For $0\le r\le1/2$,

$$
\int(2r-1-z)_+\,dH(z)\le r^2.
$$

The term with $X+Y$ vanishes. In the term with $X-Y$, write $2r-1-X+Y=(r-X)+(r-(1-Y))$. Taking positive parts gives a pointwise upper bound by two prices, one for each coordinate. Each costs $r^2/2$. This bound is sharp for every $r$ simultaneously, by $Y=1-X$.

Suppose $H$ has unit density on two intervals $[A,B]$ and $[C,D]$, where $A<B<C<D$. Let $t=(B-A)/2$. For $t\le1/4$, choose $r=2t$. Dropping the nonnegative integral over the second interval and replacing the positive part by its argument on the first gives

$$
2t(3t-1-A)\le4t^2,\qquad A\ge t-1.
$$

The three moments give an exact factorization, proved in [PairedWidth.lean](PairedWidth.lean),

$$
36t^3-48t^2+16t-1
=12t\big((3/2-2t)^2-(1/2-A-t)^2\big).
$$

Since the first interval's centre is below the pooled mean $1/2$, the right side is nonnegative for small $t$ by the preceding bound. This proves $t\ge\tau$, where $\tau$ is the unique root in $[0,0.12]$, lying strictly between $0.08097$ and $0.08098$. Reflecting $X$ about $1/2$ proves the same bound for $(D-C)/2$.

## What equality tells us

If $t=\tau$ then $A=t-1$ and the sum of the two prices is exact almost surely. The positive part of a sum equals the sum of the positive parts only if the two summands have the same weak sign. In particular

$$
(2t-X)(2t-(1-Y))\ge0\quad\text{almost surely}.
$$

Thus all the mass is in the closed rectangles $[0,2t]\times[1-2t,1]$ and $[2t,1]\times[0,1-2t]$, up to a null set. The boundary lines have zero probability under the uniform marginals. This forces the corner at the threshold. It leaves freedom to choose a law inside the two regions. The checkerboard parameters are away from the threshold, so this equality argument does not select the 120 triangle terms.

## Reproduction and scope

[PairedLaw.lean](PairedLaw.lean) states the marginal and pooled laws as integral identities on an arbitrary probability space. [PairedTail.lean](PairedTail.lean) proves the price inequality and the endpoint obstruction. The other two modules prove the moment and width conditions, sharpness of the price and the support statement above.

Use Lean 4.19.0 with Mathlib v4.19.0. With that search path set, run `python verify.py` here, or run `lake env python /absolute/path/to/verify.py` in a built Mathlib checkout. The driver builds all four modules in a fresh directory and [replays the proof terms](PairedReview.lean) against the library environment.

The Lean theorems here establish **necessity and the equality constraint**. The [full Lean proof](../lean) includes the constructive converse for all parameters. It complements the [two exact arithmetic checks](../README.md). The [separate 21-segment formalization](../../lines) proves existence at the specific checkerboard parameters.
