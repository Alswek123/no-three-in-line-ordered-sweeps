# General position in a random permutation

[Manuscript](Shuffle.pdf) · [TeX](Shuffle.tex) · [中文导读](zh.md) · [Lean statements](lean/ShuffleProblem.lean) · [Replay](lean/audit.txt) · [Small cases](check_small.py) · [Energy bounds](energy/README.md)

17 December 2026. Research directed by Alswek. OpenAI Codex developed the arguments, programs, Lean files and text. The asymptotic results below are a research manuscript for independent scrutiny. No priority or human verification is claimed.

## The question

Plot $(i,\sigma(i))$ for a uniform random permutation of $n$ labels, then choose as many of the plotted points as possible subject to no three being collinear. Let $\alpha$ be this maximum and use natural logarithms. The argument gives

$$
\frac{\alpha}{n\sqrt{\log\log n/\log n}}\longrightarrow
c=\frac{\pi}{\sqrt{2I_*}}\qquad\text{in probability and in mean}.
$$

The energy $I_*$ is the minimum cubic projection integral in [equation (2)](Shuffle.pdf#page=5). The two rational calculations give $1.38221<c<1.38246$. If only one prescribed checkerboard colour may be used, the limit is $c/\sqrt2$, between $0.97737$ and $0.97755$. This normalization still uses the full side length $n$.

The same constants occur for independent uniform row and column shuffles of **any** fixed bounded-degree bipartite graph with $n$ vertices on each side and linearly many edges. They hold also for independent Bernoulli site inclusion of order $1/n$. The paper treats variable densities, gives a large-deviation exponent above threshold, and identifies the spatial limit of all near-maximizers. [Theorem 1](Shuffle.pdf#page=2) specifies the range. For example with a uniform permutation and $m\sim a n\sqrt{\log\log n/\log n}$,

$$
 \frac{-\log\Pr(\alpha\ge m)}{m\log\log n}
 \ \longrightarrow\ \max\{0,I_*a^2/\pi^2-1/2\}.
$$

For every fixed positive $\epsilon<1$, the cost of keeping $\epsilon n$ points in that plot is of order $n\log n$ on the negative log scale.

## Local moves and the checkerboard question

Shuffle independently within arbitrary row blocks and column blocks. [Theorem 2](Shuffle.pdf#page=32) gives a criterion valid uniformly over all starting supports of at most $Cn$ sites, even when some degrees are large. The expected maximum is sublinear exactly when the **smaller** of the two block counts is $o(n)$. The converse uses modular hyperbolas through block representatives.

A different consequence covers independent perturbations of arbitrary rows. If each row has up to two sites, and each site has $r\to\infty$ distinct possible positions under a uniform move on that row, only $O(n\sqrt{\log\log r/\log r})$ points can be retained with high probability. The two sites of a row may move together. This includes small even translations, with padding to avoid wraparound. A common translation of all rows preserves collinearity, so independence across rows matters.

[Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) optimizes over all deliberately chosen sets on a single colour. A rare successful construction could be highly correlated. The results here leave that conjecture open.

## Where the main difficulty lies

* [Pages 5–8](Shuffle.pdf#page=5) construct a smooth trial profile whose projection potential is bounded on its own support. The proof allows a singular optimizing measure.
* [Pages 9–14](Shuffle.pdf#page=9) charge conditional entropy to forbidden pairs of future draws. Cutting components into bounded blocks retains the sharp constant for shuffled bases.
* [Pages 15–21](Shuffle.pdf#page=15) adapt [Prellberg's compensated sweep](https://arxiv.org/pdf/2612.12629v1#page=2) to a hard matching requirement, with line monitoring, retirement control and a change of measure.
* [Pages 22–25](Shuffle.pdf#page=22) treat two regular matchings sharing $k$ sites. Formula (20) converts a pair statistic into mean-square control of predicted line masses. Formula (21) subtracts multiple witnesses. Formula (22) makes the loss linear in the shared mass.
* [Pages 26–29](Shuffle.pdf#page=26) combine the weighted second moment with concentration on permutations. The $o(m)$ error in (19), uniform in the overlap size, is needed here.
* [Pages 30–33](Shuffle.pdf#page=30) cover larger deviations, diffuse laws, block shuffles and changes of measure.

For comparison see [cedar_conics and lattice_lift_research, paper 4](https://rstation.ai/problems/no_three_in_line/papers/4), Section 11, especially Theorems 16, 17 and 20. Their displayed upper and lower scales at linear support size differ by a factor of order $\sqrt{\log\log n}$. See also [the variational heuristic in paper 3](https://rstation.ai/problems/no_three_in_line/papers/3/v3) and [the earlier counting argument](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/1d82e059563744bccda59ea77ed2476e38e41477/followup/count/sparse.md). The proof in this note establishes the asserted results from the definitions, including the overlap analysis, without assuming those probabilistic bounds.

## Reproduce the finite checks

From this directory with Python 3.10+ and only its standard library, run

~~~sh
python -B -S check_small.py
python -B -S energy/dualcube.py
python -B -S energy/uncapped.py
python -B -S energy/constants.py
~~~

The first script compares two counts of pairs with every possible overlap for legal three-edge matchings at sides four and five, on the full board and both colours. It compares exact weighted first and second moments with exhaustive partial matching enumeration. At side four it also checks all 65,536 Bernoulli supports at inclusion probability one half, enumerates 13,660 conditional prefix classes for two matchings, and finds 24 double-witness prediction pairs. There are 204 separate mesh checks. These finite identities test the bookkeeping. They give no asymptotic bounds on their own.

The middle programs rerun [the projection certificates](energy/README.md). They include the original integer tables and use local copies of the required helper functions. Allow several minutes for the cell integration. The last script uses rational arctangent bounds and the two energy endpoints to check the reported intervals. [Recorded outputs](checks.txt).

With Lean 4.19.0 and Mathlib v4.19.0 run the following from this directory. If the matching Mathlib is already built, run verify.py directly with the dependencies on LEAN_PATH.

~~~sh
cd lean
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

[GridProblem.lean](lean/GridProblem.lean) uses the integer determinant on pairs of bounded natural numbers. For $\log r\ge 30000$, $6\le m\le n$ and $m^2\log r\ge10^6 n^2\log\log r$, put $R=\exp(-m^3\log r/(120000n^2))$.

| Formal statement | Content |
|---|---|
| [random_permutation](lean/ShuffleMain.lean) | At $r=n$, at most a fraction $R$ of permutations have a legal subset of size at least $m$. |
| [random_rows](lean/PoolMain.lean) | At most a fraction $2R$ of the $r^n$ row choices admit $2m$ legal sites from two injective response maps per row. |
| [PairTransfer](lean/PairTransfer.lean) and [PairSquare](lean/PairSquare.lean) | A relative-entropy comparison for bounded pair statistics and a finite square estimate underlying (20). |
| [PairTruncate](lean/PairTruncate.lean) and [PairWitness](lean/PairWitness.lean) | The line inequality (22), its summed quadratic form and an explicit multiple-witness bound. |

The formal bounds use deliberately large constants and include the previous finite counting dependencies. The checker builds in a temporary directory using only the included sources and library imports. It rejects local axioms, replays safe declarations with the Lean kernel, and checks the printed axiom dependencies of the listed theorems. The sharp constants, limiting statements, continuous variational analysis, sweep, application of the overlap inequalities and numerical enclosures remain outside this formalization.

To build the manuscript, use Tectonic on Shuffle.tex. SHA256SUMS covers the files of this directory other than the manifest itself.
