# Counting sets with no three in line

[22-page paper](Ranks.pdf) · [中文导读](zh.md) · [Finite inequality](lean/RankMain.lean) · [Kernel log](lean/audit.txt) · [Two spatial checks](geometry/README.md)

17 December 2026. Research directed by Alswek. OpenAI Codex developed the proof, formalization, software and manuscript. This is a research draft for independent review.

## How many choices survive the geometry?

A legal set is a subset of the integer grid with at most two points on every real line. Take an arbitrary pool of at most $Cnr$ sites of the $n$ by $n$ board, where $C$ is fixed, $r\le n$ and $r\to\infty$ at any rate. The argument gives the following upper bounds for all sufficiently large $n$.

| Legal sets drawn from the pool | Number at most |
| --- | ---: |
| All sizes | $r^{1.075n}$ |
| Size at most $n$, including permutation plots | $r^{0.794n}$ |
| One checkerboard colour, all sizes | $r^{0.788n}$ |
| One colour, at least $(\alpha-\epsilon_n)n$ points | $r^{0.697n}$ |

Here $\epsilon_n\ge0$ tends to zero and $\alpha=1.5768233968738\ldots$ is the middle root of $401z^3-1744z^2+2240z-768$. The full board uses $r=n$. The last row allows both colours as separate choices. A single member must use just one colour.

For context [rStation paper 144](https://rstation.ai/problems/no_three_in_line/papers/144) gives a fixed power saving from $n^{2n}$ and related estimates. Here the argument gives explicit exponents and allows a sparse pool. No optimality of the exponents is claimed.

## A consequence for attempts at the checkerboard problem

Suppose each row independently outputs at most a fixed number of sites and the probability of including any one site is at most $C/r$. The row can have any law. Dependence within a row is allowed. The probability that the result **contains** a legal set from the last row of the table is at most $r^{-0.091n}$ eventually. The output may be examined before choosing the subset. This includes independent even shifts of arbitrary prescribed rows. See pages 19–20 for the argument and the entropy cost of cross-row dependence.

The table bounds the number of solutions. It leaves room for individual solutions and does not settle [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) on their maximum size.

## The method

* Given the points revealed so far, predict the next point in a uniformly ordered member of the family. At every cutoff keep the smaller of each predicted probability and the cutoff. The expected total retained mass gives a decreasing curve. Its area bounds entropy.
* A pair of candidate points can be forbidden by at most one past witness. In an entropy potential chosen for a given cutoff, a vanishing probability frees exactly its clipped mass. This permits combining several cutoffs on the same set of predictions.
* A cyclic average over the three possible roles on a line introduces cube roots of rank weights. The line bound may then use a different cap for every range of heights. The proof controls the final portion of the order separately, which matters even when $r$ grows much more slowly than $n$.
* A polynomial inequality in each rank interval controls the resulting time telescoping sum. Page 12 also gives a strict exponent saving without numerical tables. The last row uses a new projection test on the [sixteen contact polygons](../../checkerboard/octagon/).

## Reproduction

Use Python 3.10 or later from this directory with assertions enabled.

~~~sh
python -B -S check.py
python -B -S small.py
python -B -S geometry/dualcube.py
python -B -S geometry/contact.py
~~~

[Rank output](rank.txt) lists the exact normalized endpoint sums and node digests. The generator tests chord errors. A second procedure receives just the weight nodes, recomputes lower cube roots by integer Newton iteration and tests Bernstein coefficients throughout the same cells. The scripts also check the rational comparisons behind the reported exponents. The [small examples](small.txt) check the local rules on every prefix, with floating arithmetic only for the displayed logarithmic potential comparison.

The **two additional C++ checks** in [geometry](geometry/README.md) certify the lower bound across the continuous polygonal domain. Their results are required for the last row. No search step, linear programming package or floating point optimization is needed for replay.

The [Lean guide](lean/README.md) describes the proved finite statements. The full asymptotic argument, geometric computations and probability consequences have not been formalized. Rebuilding [the paper](Ranks.tex) requires the three included vector figures and a LaTeX installation with the indicated packages. The figures can optionally be regenerated with Python and ReportLab using `python -B figures.py`. The numerical traces are illustrative.

The authoring process used automated proofs and checks. It does not establish independent human verification or priority.
