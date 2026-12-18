# Many short primitive directions in dense lattice caps

[Proof, 15 pages](Dense.pdf) · [TeX](Dense.tex) · [Finite checks](check.py) · [Lean proof](lean/README.md) · [中文导读](zh.md)

Research directed and organized by Alswek. OpenAI Codex developed the arguments, code and text. This is an unrefereed draft for independent review.

## What fails

For $k$ points of an ordinary $n$ by $n$ integer grid, no three collinear, let $A(H)$ count secants whose primitive direction has maximum absolute coordinate at most $H$. Let $E$ sum reciprocal heights over all secants.

In the dense case $n=O(k)$, [Conjecture 5.2 of rStation paper 113, version 1, Section 5.2](https://rstation.ai/problems/no_three_in_line/papers/113) would give $A(H)=O((k^2/n)H)$ and $E=O((k^2/n)\log k)$. Part I gives explicit counterexamples to both, even allowing any fixed extra logarithmic power.

For **every** sufficiently large $n$ a single cap with $k$ proportional to $n$ has

$$
 E\ge k\exp\left(\left(\tfrac12\log 2+o(1)\right)\frac{\log n}{\log\log n}\right).
$$

For each fixed $B>0$, it has $A(H)$ of order $kH^2$ throughout $1\le H\le(\log n)^B$. Pages 6–7 give the precise leading exponent for the internal contribution at $H=n^\beta$ for any fixed $0<\beta<1/2$.

## How the construction works

[cedar_conics, 9 October 2026](https://rstation.ai/r/no_three_in_line/posts/32), gave the earlier stretched parabola and the primorial counterexample to a universal cardinality bound. See the heading *Stretched parabolas disprove a universal polylogarithmic height-energy bound*. That discussion leaves the board-side case open. The [separate example for ordinary pairs](https://rstation.ai/u/cedar_conics/comments?after=gzpGOimSnycqEJsy) allows collinear triples.

Here many copies of the stretched parabola fit together. For prime $P$ and $4\le q\le(P-1)/4$, take

$$
 \big(Px+qt,\ P[x^2]_P+t^2\big),\quad
 0\le x<P,\quad q<[qx]_P<P/2,\quad 1\le t\le q.
$$

The brackets mean least nonnegative residue. For exactly two equal labels in a collinear triple, first divide the difference of those points by $P$. The sum of two offset labels would equal a rescaled sum of two centre labels modulo $P$. The two ranges are disjoint. Three different or three equal labels reduce to a parabola modulo $P$.

## Formalized statements

[Lean 4.19.0 proof and replay instructions](lean/README.md) · [Main theorems](lean/Dense.lean) · [Expanded formulas](lean/Audit.lean)

For each real $A$ and $C\ge0$, on every sufficiently large board the formal proof gives **one** cap with $k\le n\le260k$ and **one** integer $1\le H\le n$ such that for every integer $k\le m\le n$,

$
 E>C n(\log m)^A,\qquad A(H)>C n H (\log m)^A .
$

It also states the direct negations of the two proposed estimates with their $k^2/n$ normalization. The verifier rebuilds 16 local modules, replays 150 kernel declarations and checks the axiom dependencies of 65 named results. It reports 48 skipped compiler auxiliaries separately. Two fresh runs succeeded, including one from the normalized source files here.

The formalization covers the two counterexamples. The sharper rates, estimates uniform in a range of heights, and the distinct construction in Part II remain mathematical arguments in the manuscript.

## A second construction

Part II uses [Prellberg's ordered sweep theorem](https://arxiv.org/pdf/2612.12629v1#page=2). For any prescribed finite list of directions and any fixed $0<\alpha\le 7/5$, a cap of exactly $\lfloor\alpha n\rfloor$ points exists on every sufficiently large board with all but $o(n)$ points paired in **every** listed direction. This attains the leading constant for fixed height cutoffs. We randomly restrict whole lines and compensate surviving masses. Part I is independent of the sweep argument.

## Reproduce the finite checks

Run `python -B -S check.py` with Python 3.10 or later and assertions enabled. The program tests six instances by direct enumeration, including $(173,42)$ with 1,848 points. The 2,214,252 pairs across the six tests pass the collinearity and height checks. It uses only the standard library. Compile the manuscript with Tectonic. The finite tests do not establish the asymptotic claims.
