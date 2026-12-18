# How concentrated must one colour be?

[28-page proof and diagrams](Density.pdf) · [中文导读](zh.md) · [TeX](Density.tex) · [Arithmetic transcript](results.txt) · [Lean scope](lean/README.md)

18 December 2026. Research directed by Alswek. OpenAI Codex developed the mathematical arguments, programs, computations, formalizations and text. Research draft for independent review.

## Four results and their hypotheses

Use one colour of an $n$ by $n$ checkerboard. Every row, column and diagonal of slope $\pm 1$ has capacity two. Put $L=\alpha/2$, with $\alpha=1.5768233968738\ldots$ the middle root of $401X^3-1744X^2+2240X-768$. A sequence is near optimal when its mass is $(\alpha+o(1))n$. The number $h=0.06350478436\ldots$ is defined algebraically on page 4.

1. **Sharp peak.** Nonnegative site weights on a near-optimal sequence must satisfy $\liminf n\max_v w_v\ge4/h=62.98738023955\ldots$. Even with capacity two on every line, there are weights of mass $\alpha n-O(1)$ and peak at most $4/(hn)$. The lower bound comes from two narrow ends of a hexagon. A different triangle mixture realizes it.
2. **Sharp packing rate with partial direction tests.** Pairwise disjoint near-optimal point sets on one prescribed colour number at most $(h/4+o(1))n$, even if only their average size is specified. One can attain this rate with each set near optimal, no four points on any line of a set, and no three on the basic lines and one of the families below. The proof compensates for used sites in successive sweeps.
3. **Modular obstructions.** Suppose a near-optimal sequence of actual sets with no collinear triples exists. Any nonzero polynomial modulo a prime $p\ge n$ of total degree at most 125 misses more than $n/64000$ of its points eventually. This remains true for any bounded collection of such equations with total degree at most 125 and possibly different primes. The estimates used on page 9 are external mathematical inputs.
4. **Short repeated vectors.** On the same hypothesis one can choose at least $\lfloor n/150000\rfloor$ groups of 25 pairs each. Within each group all 25 pairs have one common nonzero displacement with each component at most $10\sqrt n$ in absolute value. No endpoint is reused, even across groups. With $(26/5)\sqrt n$ one can take $\lfloor n/13000000\rfloor$ groups. At any fixed positive multiple of $n$ one can require a positive linear number of groups with distinct displacements up to sign.

For assertion 2 transform an original primitive step $(a,b)$ to the primitive direction of $(a+b,a-b)$ and let $d$ be its largest absolute component. One choice tests all $d\le n^{1/64}$. Another tests $61\mid a+b$, plus $d\le n^{1/10000}$ or $d\ge n^{9999/10000}$. The fixed congruence has natural density $1/62$. Both results concern many sets with no common vertices. [A different result for one set](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/tree/c1eaf82dd848b0e9bb7cbe9b48029c29f04b2e10/followup/mono/parity) tests a family of density 55%.

[Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) asks for actual near-optimal sets with **no three on any line**. It remains open in this work. Assertion 1 is fractional. Assertion 2 permits triples in other directions. Assertions 3 and 4 give necessary conditions.

## Reproduce

Use Python 3.10 or later, without optimization. The first command requires only the standard library. The two Lean commands need a configured Lean 4.19.0 and Mathlib v4.19.0 as described in [the build guide](lean/README.md).

~~~sh
python -B -S verify.py
python -B -S lean/verify.py
python -B -S outerlean/verify.py
~~~

The numerical search is outside the verification. The 107 rows of [outer.txt](outer.txt) give the definitive weights and vertices, with one row per **uniform** triangle. They form a different construction from the previous 120 vertex marks on 107 triangles. Each of seven entries in a row, first the probability and then the three coordinate pairs, has four integers for $(x+yw+zw^2)/d$, with $w^3=24w-14$ and $4<w<5$.

| File | What it checks |
|---|---|
| [field.py](field.py) | Ordered cubic-field arithmetic and the parameters. |
| [witness.py](witness.py) | Exact spline laws, support and a recursive overlap bound. |
| [angles.py](angles.py), [bins.py](bins.py) | Two upper estimates on 179 primitive directions. Both use the same triangles. |
| [energy.py](energy.py), [edges.py](edges.py) | Two exact integrations of the quadratic test using the same prices and field arithmetic. |
| [checks.py](checks.py) | Price identities, corner dictionary, margins and three deliberately invalid inputs. |
| [lean](lean/README.md) | Finite implications for the peak and repeated displacements, conditional on the inputs stated there. |
| [outerlean](outerlean/audit.txt) | Kernel replay for the 107 uniform outer triangles, including the continuous projection identities. |

To typeset, run `tectonic Density.tex` from this directory. The vector figures are included. Their optional generator [figures.py](figures.py) uses ReportLab and Pillow. The colour map is an illustration only.

The proof of the disjoint packing rate uses [the selective sweep proof](../../mono/selective.md) based on [Prellberg's discrete wavefront](https://arxiv.org/pdf/2612.12629v1#page=2). The modular application invokes [Mak and Zaharescu, Theorem 1(1)](https://arxiv.org/pdf/1110.4691#page=3) and [Le Quang-Ham, Corollary 8.3](https://arxiv.org/pdf/2609.33327v1#page=21). Neither of these point-counting results has been formalized here.
