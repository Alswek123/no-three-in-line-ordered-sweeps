# A lower bound of 1.568603294 for the no-three-in-line constant

[Proof (PDF)](Square.pdf) · [Source](Square.tex) · [中文说明](zh.md) · [Arithmetic](margins.txt) · [Lean scope](lean/README.md)

Let $F(n)$ be the largest size of a subset of the ordinary $n$ by $n$
integer grid with no three distinct collinear points. Our proposed
computer-assisted bound is

$$
\liminf_{n\to\infty} F(n)/n\ \ge\ 1568603294/10^9.
$$

Thus **every sufficiently large grid** admits at least
$\lceil 1.568603n\rceil$ such points. We have no practical starting
value of $n$. The argument uses
[Prellberg's Theorem 2](https://arxiv.org/pdf/2612.12629v1#page=2),
a result in a preprint. It does not resolve the conjectured value 2
or the [checkerboard problem](https://arxiv.org/pdf/2605.09215v2#page=9).

For comparison, the coefficient listed under NW2026-98aB in
[entry 98a](https://teorth.github.io/optimizationproblems/constants/98a.html)
on 17 December 2026 was $115613761369791803/73728000000000000$.
The numerical difference exceeds 0.00049129. This is a comparison with
that particular entry. We make no priority claim.

## Why the input works

The two integer arrays in [v160.dat](v160.dat) determine a density
constant on open cells and a continuous clock affine on each half-cell.
The clock orders the sites. Lines with a lot of mass are useful for
the objective but can generate too many pairs of earlier sites
collinear with a later one. Page 3 counts primitive directions, page 4
turns this competition into an integral bound, and page 5 handles the
full line loads. Pages 6–9 certify the integral uniformly in the pivot,
including between nodes. The 32 sectors partition **positions**.
Each sector handles all slopes and all four direction charts.

The search started from the earlier [warped wavefront and subsequent
fits](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/5a5d50843ff26b5ef443c76669d2be47d0132234/construction.md#source-of-the-search).
We refined the density and clock on larger grids and tuned them against
sampled line and earlier-pair constraints before rounding. We adapted
the [one-colour enclosure](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/tree/5a5d50843ff26b5ef443c76669d2be47d0132234/followup/mono/angle160)
to the full square. Here the pair coefficient uses $3/\pi^2$ with
**no** parity discount. There is no extra terminal region in this input.
The search itself plays no role in verifying the answer.

The integral bound scales quadratically with the multiplier and line
loads scale linearly. With $\gamma=25097652704/25097634175$,
the line bound is below 1.999045. The common angular acceptance rule
gives a pair coefficient below $1-8.30\cdot10^{-10}$.
The proof uses $\varepsilon=10^{-11}$. The largest accepted
$V/(NU^2)$ is $1842323432599/560000000000$ in sector 16 at refinement 20.

## Quick checks

From this directory with standard Python 3.10 or later, run

~~~sh
python -B -S verify160.py
python -B -S rescale.py
~~~

The first command checks the input hash, clock and density constraints,
short lines, subdivision counts, scores in the summaries, and arithmetic
at multiplier 1. The second checks an independent
cell-intersection calculation of the short lines, all six stage totals,
and the **final** mass, pair margin and line margin. Both read the
[records](records/). Neither recomputes the complete cover.
See [arithmetic.txt](arithmetic.txt) and [margins.txt](margins.txt).

## Exhaustive computation

Use C++20 with signed 128-bit intermediates and signed overflow traps.
These commands may run for hours. Choose the number of workers to suit
the machine.

~~~sh
clang++ -std=c++20 -pthread -O3 -ftrapv sector.cpp -o sector
python -B -S verify160.py --exe ./sector --threads 8
~~~

To disable the column band optimization and save each sector separately,
use a fresh output directory such as `second`. The two final arguments
are the first and last sector, inclusive, in descending order. One can
resume by passing the highest unfinished sector in place of 31.

~~~sh
clang++ -std=c++20 -pthread -O2 -ftrapv unpruned.cpp -o unpruned
python -B -S sectors.py ./unpruned 8 second 31 0
python -B -S verify160.py --other second
~~~

The first full cover is in [records](records/). On 18 December 2026 a
full rerun with the column band disabled finished. All 32 sectors and
all recorded per-level fields agreed, including the accepted maxima,
subdivision counts and diagnostic digests. The [comparison transcript](comparison.txt)
is the output of the last command above comparing the two completed
record sets. It checks the second run after computation.

The two C++ programs share their scoring and subdivision logic,
so agreement tests the band optimization and reproducibility. The
diagnostic unsigned digests are never used to certify an inequality.

| Initial triangles | Tests | Accepted leaves | Unresolved |
|---:|---:|---:|---:|
| 10,240,000 | 14,536,936 | 13,462,702 | 0 |

## Check the tightest score separately

An arbitrary-precision Python scorer evaluates each prescribed triangle
directly. In particular the first command should yield an integer score
of `7369293730396000`. The second checks four subdivided parents and
twelve accepted examples. See [inputs](sample.txt) and [output](spots.txt).

~~~sh
python -B -S spot160.py 20 2240 2098 2883 0
python -B -S spot160.py
clang++ -std=c++20 -pthread -O3 -ftrapv sample.cpp -o sample
./sample v160.dat sample.txt
~~~

For the origin of the tightest sample, the following optional
diagnostic adds the location of each level's maximum accepted score to
standard error and repeats sector 16.

~~~sh
clang++ -std=c++20 -pthread -O3 -ftrapv witness160.cpp -o witness
python -B -S sectors.py ./witness 3 maxlog 16 16
~~~

## Lean scope

The [kernel replay](lean/audit.txt) checks 99 declarations from six local
modules, plus axiom dependencies for 29 targets. It skips 14 unsafe or
partial compiler auxiliaries. The [conditional implication](lean/PlaneResult.lean)
takes the envelope data, score bounds and discrete errors as hypotheses.
The full search over pivots, the asymptotic passage and the external
probabilistic theorem remain outside Lean. See the
[replay instructions](lean/README.md).

Run `python -B -S maps.py` to regenerate the figures and
`tectonic Square.tex` to typeset the proof.
[SHA256SUMS](SHA256SUMS) covers the other distributed files in this directory.

Research directed by Alswek. OpenAI Codex developed the construction,
computation, local formal proofs and text. Research draft for review.
No independent human verification is asserted.
