# Exact inclusion probabilities for no-three-in-line sets

[Paper](Balance.pdf) · [Chinese guide](zh.md) · [Source](Balance.tex) · [Lean proofs](lean/README.md) · [A finite law](law.tsv)

Suppose the sites of an $n$ by $n$ grid have ordered nonnegative
rational masses $m_i\le K/n$, of total $M\ge cn$. Let $c,K$ be fixed.
Test every line and every positive site $v$, using some fixed $0<\varepsilon<1$.

$$
\sum_{i\in L}m_i\le 2-\varepsilon,\qquad
\sum_{j<i<v,\ j,i,v\ \mathrm{collinear}}m_jm_i
\le(1-\varepsilon)\log n.
$$

The proposed theorem gives a deterministic polynomial-time construction
for every sufficiently large $n$. It returns a list of at most $n^2+1$
legal point sets with rational probabilities. It has three guarantees.

* The probability of selecting $i$ is **exactly** $m_i$.
* Every outcome of positive probability has size $\lfloor M\rfloor$ or
  $\lceil M\rceil$. It contains no three collinear points in any direction.
* On every axis-parallel rectangle the count in **each** outcome differs
  from the target mass by $O(n^{1-\delta})$, for a fixed $\delta>0$.

The running time is polynomial in $n$ and the input bit length. Its
exponent is very large. We do not give a practical starting value of $n$.
Page 29 also treats the two boundary bounds $2$ and $\log n+O(\log\log n)$
by reducing the masses uniformly, losing $O(n\log\log n/\log n)$ in total.

## How the proof works

The starting point is [Thomas Prellberg's discrete wavefront
construction](https://arxiv.org/pdf/2612.12629v1), especially Theorem 2
and Lemmas 3–4. Existence of exact marginals by itself under fixed
slack can also be obtained from his uniform estimates by increasing
masses slightly and then thinning. The simultaneous size, discrepancy
and deterministic construction requirements motivate the argument here.

| Pages | Step |
|---|---|
| 4–10 | Round trial probabilities, stop sites locally, track a product estimate through both continuations. |
| 11–13 | Bound the cost of local stops by expanding products of fixed degree. |
| 14–18 | Treat small directions with a product. Control the others using a centred second moment and a payout restricted to first selections. |
| 19–23 | Construct responses to arbitrary site prices and enforce count tests, including when one price dominates. |
| 24–28 | Reserve tiny coordinates. Approximate nearby targets and correct the average by an exact rational linear solve. |
| 29–30 | Give the two slack regimes and the applications to the square and the checkerboard. |
| 31–35 | Illustrate a finite law, state the scope of the local proofs, and give sources. |

Applied to the previously checked geometric inputs, this gives
deterministic constructions attaining the same proposed coefficients,
[1.148101801 for either prescribed colour](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/tree/293d4feb72a1241dc851aebc1f07c90167043770/followup/mono/angle160)
and [1.568603294 on the ordinary grid](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/tree/293d4feb72a1241dc851aebc1f07c90167043770/followup/sweeps/ordinary160).
The geometric verifications are separate. [Checkerboard Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9)
still asks for a substantially larger coefficient on one colour.

## Finite checks

From this directory with standard Python 3.10 or newer, run

~~~sh
python -B -S paths.py
python -B -S mixture.py
python -B -S check.py
~~~

* [paths.py](paths.py) traverses four finite trial trees with artificial
  thresholds. The 454 leaves and 73,168 conditional product checks
  exercise the updates. An intentionally unrestricted payout violates
  the lower estimate, as illustrated on page 31.
* [mixture.py](mixture.py) uses a different ten-site example in one
  colour of a seven by seven square. Enumeration supplies 140 candidate
  pairs of donor sets for the price queries. The script makes 926
  price queries, solves the correction problem and compresses 102
  positive outcomes to eleven. It checks the probabilities at every
  site and the two possible sizes. The final law must match [law.tsv](law.tsv).
* [check.py](check.py) separately reads the table and the concrete rows
  in the Lean code. It checks normalization, marginals, size
  probabilities, coordinates, parity and all determinants. Three
  intentionally corrupted inputs are rejected.

Expected output is in [checks.txt](checks.txt). The universal algorithm
is given as a mathematical construction. These small tests exercise
its separate steps. They do not implement a full large-grid solver
or validate all asymptotic estimates.

## Formal and written arguments

The [audit](lean/audit.txt) covers thirteen local modules and 122 kernel
declarations. It skips 105 unsafe or partial compiler auxiliaries.
It checks the axiom dependencies of 63 named theorems.

[BalanceSets.lean](lean/BalanceSets.lean) proves a conditional
pricing-to-distribution theorem. [BalanceExample.lean](lean/BalanceExample.lean)
proves the finite distribution directly, with no price hypothesis.
The full probabilistic and asymptotic arguments have not been formalized.

Use `tectonic Balance.tex` to build the note. [SHA256SUMS](SHA256SUMS)
covers all other distributed files in this directory.

Research directed by Alswek. OpenAI Codex developed the proof,
computations, local formalizations and text. Research draft for
independent review. No external endorsement or priority claim.
