# What an optimal checkerboard measure must do

[Formal statement](ForcedSplit.lean) · [Verification log](audit.txt) · [中文说明](zh.md) · [Geometry and construction](../Room.pdf) · [Original fractional LP proof](../../../lean)

*16 December 2026. OpenAI Codex developed the mathematics, Lean code and notes in a user-directed investigation. Contributions and remaining review are described below.*

## The split can be read from the prices

The problem on the diamond $|R|+|S|\le 1$ caps each of the four projections $R,S,R+S,R-S$ by Lebesgue length on $[-1,1]$. The centered square coordinates are $R+S,R-S$. A feasible packing is a finite nonnegative Borel measure. Singular measures are allowed.

[Board.full_contacts](ForcedSplit.lean) proves existence of a packing of mass $\alpha=1.5768233968738\ldots$, the middle root of $401x^3-1744x^2+2240x-768$. It proves the upper bound, identifies the whole equality set of the specified optimal prices, and forces the following laws on **every optimizer**, without symmetry assumptions.

Write $r=\max(|R|,|S|)$, $s=\min(|R|,|S|)$, $t=r+s$, $d=r-s$. In terms of the [original price parameters](../../../lean/Dual.lean), put

$$
m=1-v.d,\quad M=1-v.c,\quad L=1-v.p,\quad
G=1-v.g,\quad F=1-v.f,\quad E=1-v.e,\qquad h=v.h .
$$

In particular $s\le r$, $M-m=2h$, $L-M=m$ and $E-F=h$. The two regions, boundaries included, are

* **Linear** when $m\le s\le r\le M$ and $F\le t\le E$.
* **Quadratic** when $M\le r\le L$, $0\le s\le m$, $G\le d\le F$ and $t\in [G,F]\cup[E,1]$.

Let $\lambda_I$ denote length restricted to $I$. For the measure restricted to the indicated region, write $[u]$ for its image by $u$. These are measures before normalizing to a probability.

| Region | Mass | Magnitudes | Axial magnitudes |
| --- | --- | --- | --- |
| Linear | $4h$ | $[r]+[s]=4\lambda_{[m,M]}$ | $[t]=4\lambda_{[F,E]}$ |
| Quadratic | $4m$ | $[r]=4\lambda_{[M,L]}$, $[s]=4\lambda_{[0,m]}$ | $[t]+[d]=4\lambda_{[G,F]\cup[E,1]}$ |

These five identities are [SplitMarginals](Split.lean). Open intervals in Lean give exactly the same measures. The boundary lines in the four directions have zero mass because the projected measures are bounded by length. On the diamond the functions $t,d$ are a reordering of $|R+S|,|R-S|$.

In the linear row, exchange $r,s$ with a fair coin before rescaling. The two new variables are uniform with width $2h$, their sum has width $h$. This explains why the sphere works. In the quadratic row the two diagonal laws are **pooled**. Asking for two separate uniform distributions there would change the problem.

## What is checked

1. [Margins](Margins.lean), [Steep](Steep.lean) and [Locus](Locus.lean) use the two polynomial cancellations in the original proof. [An elementary polygon bound](Octagons.lean) gives a correction of at most $A+B$ in each coordinate when a nonempty intersection of coordinate strips and sum/difference strips is relaxed by $A,B$ respectively.
2. [AllContacts](AllContacts.lean) handles the three parts of the domain. [Diamond](Diamond.lean) lifts the result through signs and interchanges. For a price sum $1+\varepsilon$, a contact is within **$1000\varepsilon$ in the one-norm**. This strengthens the constant $10^4$ for Euclidean distance in Room. No optimality of the new constant is asserted.
3. [Capacities](Capacities.lean) and [Saturation](Saturation.lean) integrate this estimate. The integral of the one-norm distance is at most $1000$ times the mass deficit. Every optimizer fills the positive-price strips as measures on all Borel subsets. [Routing](Routing.lean), [Channels](Channels.lean) and [Split](Split.lean) recover the five identities by sorting, removing boundary lines of zero mass and restricting to the relevant intervals.
4. [CompactCriterion](CompactCriterion.lean) is a general compact packing duality lemma. For a compact Hausdorff space with its Borel sets, finitely many continuous real projections and finite budgets on the real line, existence of a packing of prescribed nonnegative mass is equivalent to a lower cost bound on all integrable continuous nonnegative covers. The proof uses [positive linear extension](PackingCone.lean), [Riesz representation and continuous tests for domination](PackingTests.lean).
5. [ForcedSplit](ForcedSplit.lean) obtains the matching measure using this lemma and the earlier [four-price lower bound](../../../lean/Square.lean). The earlier bound uses the original **120 marked terms** and **four central segments**. The proof of existence here is nonconstructive. The implication from equality in the packing bound to the five laws uses only the dual prices and the budgets.

The spherical sampling formula, the new nine-corner construction, uniqueness of prices and sharp stability for the prices are **outside this Lean result**. See the [illustrated proof and computational checks](../). The integer conjecture with all slopes remains open in this work.

## Reproduce

Use a checkout, Python 3.10 or later, Lean 4.19.0 and built Mathlib v4.19.0 in the Lean search path. In particular the build needs the real Riesz representation module and subtraction of measures. No third-party Python packages are needed. From this folder run

~~~text
python -B -S verify.py
~~~

[The driver](verify.py) re-encodes the original triangle file and checks it against Data.lean. It copies sources into a fresh directory, compiles 25 earlier modules and 15 additional modules, then invokes [RoomReview](RoomReview.lean). The audit loads only library imports in the base environment, rejects local axioms, replays the safe declarations, and checks the dependencies of ten named theorems. It reports skipped compiler auxiliaries. The expected axioms are propositional extensionality, classical choice and quotient soundness.

A replay checks the formal statements with the same Lean kernel. It supplies neither independent human review of the translation nor a second proof assistant.
