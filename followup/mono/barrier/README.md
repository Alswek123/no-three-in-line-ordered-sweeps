# Which directions force a triple?

[Manuscript](Barrier.pdf) · [TeX](Barrier.tex) · [中文导读](zh.md) · [Finite proofs](lean/README.md) · [Projection checks](geometry/README.md) · [Two small boards](examples.txt)

17 December 2026. Research directed by Alswek. OpenAI Codex developed the mathematics, programs, Lean files and manuscript. This is a research draft for independent review.

## A threshold for the first missing direction

Start from **any** set on one colour of an $n$ by $n$ checkerboard, with at most two sites on each row, column and diagonal of slopes $1$ and $-1$, and with $\alpha n+o(n)$ points. Here $\alpha=1.5768233968738\ldots$ is the [four-direction optimum](../../checkerboard/exact/README.md).

Move every point by $(d,d)$ with independent uniform $d$ in $\{0,\ldots,r-1\}$, with $r=o(n)$ and $\log r/\log n\to1$. Keep distinct images, without wrapping. For example, take $r=\lfloor n/\log n\rfloor$. A direction is missing if no parallel line in it contains three distinct image sites. Use primitive directions, ordered by the largest absolute coordinate, excluding the axes and two main diagonal directions.

Write $B=\sqrt{n/\log n}$. After division by $B$, [Theorem 1](Barrier.pdf#page=2) gives the following limits in probability for the first missing height.

| Directions | Limit |
|---|---:|
| Mixed parity | $\sqrt{\alpha/6}=0.512644\ldots$ |
| Both coordinates odd | $2\sqrt{\alpha/6}=1.025288\ldots$ |
| All nonbasic directions | $\sqrt{\alpha/6}$ |

For a class with constant $h$, the log of one plus the number missing up to height $\lambda B$, divided by $\log n$, tends to $(1-h^2/\lambda^2)_+$. The proof uses the [concentration of the starting points](../../checkerboard/octagon/Octagon.pdf#page=4), a second moment and elementary Fourier sampling on prime denominators. There is no angular table in this argument.

If all points on a diagonal of slope 1 move together, independently from one such diagonal to another, we obtain bounds from $h/\sqrt{2}$ to $h$ for the normalized first missing height. The example on page 4 shows why events with the same three moves must be grouped.

## A barrier for ordered sweeps

On one colour put masses of total $(c+o(1))n$, at most $\tau\to0$ per site, with the same four basic capacities up to $o(1)$. Order the sites arbitrarily and put $H=\lfloor\min(n,1/\tau)\rfloor$. At each site count the products of masses of unordered earlier pairs collinear with it on a tested line. Take the mass-weighted average, divided by $\log H$.

* For $c=\alpha$, testing all nonbasic directions through $H$ makes this normalized cost asymptotically greater than $2.12505835$.
* Under a budget of $1+o(1)$, testing all those directions forces $c<1.3597$. Testing all of them through $\sqrt H$ with the **same** budget forces $c<1.5767723$.
* For $c=\alpha$, under that budget, the logarithmic share of any tested family has upper limit below $0.87$. Weight each primitive normal of height $b$ by $b^{-2}$. A fixed family with natural density by height has the same limiting logarithmic share. The [proof](Barrier.pdf#page=17) covers irregular or changing families as well.

These restrictions apply to diffuse masses used in a particular sufficient criterion. They do not give an upper bound of $1.3597n$ on arbitrary point sets.

## Many triples survive deletion

[Theorem 5](Barrier.pdf#page=19) permits much smaller perturbations, including independent even horizontal translations of entire rows. For $r\to\infty$ use a common displacement law with atoms at most $1/r$ and displacements of size $o(n)$. Set $H=\lfloor r/2\rfloor$. With exponentially small failure probability, even after deletion of up to $\varepsilon n$ points for a sufficiently small fixed $\varepsilon>0$, at least $3.3508 n\log H$ unordered triples remain in the nonbasic directions through $H$. A second bound holds simultaneously over all families of share at least $0.87$ up to the smaller cutoff specified on page 19.

## Verification and scope

The [Lean replay](lean/audit.txt) covers finite line, probability and numerical implications. Two different C++ enclosures and two integral evaluations check the projection tables used only in the second part. Run `python -B -S example.py` for the two small experiments. See [geometry](geometry/README.md) and [Lean](lean/README.md) for the remaining commands. The full asymptotic proofs and their application to the stated random experiments require separate review.

The [all-direction problem](https://arxiv.org/pdf/2605.09215v2#page=9) allows any coordinated choice. None of the claims here excludes a single successful configuration or proves Conjecture 2.
