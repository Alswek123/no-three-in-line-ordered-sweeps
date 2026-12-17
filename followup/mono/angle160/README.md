# A monochromatic all-direction sweep with coefficient 1.148101801

[Proof (PDF)](Sweep.pdf) · [Source](Sweep.tex) · [中文说明](zh.md) · [Lean audit](lean/audit.txt) · [Arithmetic](margins.txt)

Let $D(n,e)$ be the maximum size of a no-three-in-line subset of an
$n$ by $n$ planar grid with prescribed checkerboard colour $e$.
The proposed computer-assisted bound is

$$
\liminf_{n\to\infty}D(n,e)/n\ \ge\ 1148101801/10^9,\qquad e\in\{0,1\}.
$$

In particular both colours admit at least $\lceil 1.1481n\rceil$ points
for sufficiently large $n$. We have no practical value for the threshold.
This improves the [previous bound in this project](../README.md).
[Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9)
asks for a limit near $1.576823397$ on the better colour and remains open.

## Why the input works

The two arrays in [m160.dat](m160.dat) specify density on open cells and
an order interpolated from the time at each vertex. We use
[Prellberg's ordered sweep theorem](https://arxiv.org/pdf/2612.12629v1#page=2).
The main difficulty is bounding, at every pivot, the combined effect of
pairs of earlier sites on lines through it. Page 3 converts the parity
restriction to a factor of one half in a slope integral. Pages 6–9 bound
that integral on the continuum of pivots by subdividing into triangles.
The 32 sectors partition the **pivot positions**. Every sector considers
all four direction charts and the full slope interval.

The original computation certified a slightly smaller multiplier.
The angular scores are homogeneous of degree two in the final multiplier
and the line loads are linear. Hence the very same records suffice for
the multiplier $73478515264/51957118025$. The tightest accepted ratio is
$26950559920549541/(8192\cdot10^{12})$ in sector 01 at refinement 64.
The resulting pair coefficient is at most $1-1.64\cdot 10^{-10}$.
The argument uses a fixed $\varepsilon=10^{-11}$.

## Quick checks

From this directory with standard Python 3.10 or later, run

~~~sh
python -B -S verify160.py
python -B -S rescale.py
~~~

The first command checks the input hash, clock and density constraints,
short lines, subdivision counts, scores in the summaries, and arithmetic
at the original multiplier $1.414213$. The second checks an independent
cell-intersection calculation of the short lines, all five stage totals,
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

Both runs completed. After stripping timings the 32 pairs of text files
agreed byte for byte. [Comparison](comparison.txt). Only one copy is
included. The two C++ programs share their scoring and subdivision logic,
so agreement tests the band optimization and reproducibility. The
diagnostic unsigned digests are never used to certify an inequality.

| Initial triangles | Tests | Accepted leaves | Unresolved |
|---:|---:|---:|---:|
| 6,553,600 | 13,151,928 | 11,502,346 | 0 |

## Check the tightest score separately

An arbitrary-precision Python scorer evaluates each prescribed triangle
directly. In particular the first command should yield an integer score
of `26950559920549541`. The second checks four subdivided parents and
eight accepted examples. See [inputs](sample.txt) and [output](spots.txt).

~~~sh
python -B -S spot160.py 64 8192 319 8287 0
python -B -S spot160.py
clang++ -std=c++20 -pthread -O3 -ftrapv sample.cpp -o sample
./sample m160.dat sample.txt
~~~

For the origin of the first four sample rows, the following optional
diagnostic adds the location of each level's maximum accepted score to
standard error and repeats sector 01.

~~~sh
clang++ -std=c++20 -pthread -O3 -ftrapv witness160.cpp -o witness
python -B -S sectors.py ./witness 3 maxlog 1 1
~~~

## Lean scope

~~~sh
cd lean
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

The [replay](lean/audit.txt) uses Lean 4.19.0 and Mathlib v4.19.0.
It checks 8 local proof modules, 130 kernel declarations and 35 named
targets, skipping 14 unsafe or partial compiler auxiliaries. The targets
include primitive same-colour steps, local envelope and interpolation
inequalities, bin integrals, the rational margins, and a
[conditional conclusion](lean/SweepResult.lean). The hypotheses of that
conclusion include the envelope and score data and discrete errors.
The Lean check does not verify the C++ traversal, the full asymptotic
transfer, or the probabilistic theorem. See page 10 of the note.

The data file is the complete numerical input. Reproducing the optimization
that suggested it is unnecessary. The illustrations can be recreated with
`python -B -S maps.py` and the paper built with `tectonic Sweep.tex`.
[SHA256SUMS](SHA256SUMS) covers all other distributed files in this folder.

Research directed by Alswek. OpenAI Codex developed the construction,
computation, local formal proofs and text. Research draft for review.
No priority claim or independent human verification is asserted.
