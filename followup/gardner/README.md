# Small maximal lattice caps and the cost of prescribed points

[Paper](Blocking.pdf) · [Text](paper.md) · [中文导读](zh.md) · [Lean guide](LeanGuide.md) · [Reproduce the checks](supplement/README.md)

[Paper and AI review at rStation](https://rstation.ai/problems/no_three_in_line/papers/147/v1)


On an $N$ by $N$ integer grid, keep adding points with no three collinear. How few points suffice to make every further move illegal? Denote this minimum by $I_N$, the parameter in [OEIS A277433](https://oeis.org/A277433). The largest cap has a different size parameter, $F_N$.

## Results for all sufficiently large grids

Write $u(N)=\log N/\log\log N$ and let $\Delta(x)$ be the largest divisor count among positive integers up to $x$. We prove

$$
 N^{4/5}\exp(-Cu(N))\le I_N\le N(\log N)^C/\Delta(\sqrt N).
$$

* **Why so many points are necessary.** A primitive step of height $h$ can reach $O(N/h)$ sites on one line. Theorem C bounds the sum of the reciprocal heights over pairs of a $k$-point cap by $k^{5/4+o(1)}$ on grids of polynomial side. A second congruence within the largest residue classes gives the exponent $5/4$.
* **How to finish early.** The upper construction uses a stretched parabola, translations and two primes. Its factor of improvement over a linear construction exceeds every fixed power of the logarithm. Theorem B shows sharpness up to logarithmic powers if the cap is split into conic parts and secants internal to the parts must cover a fixed fraction of the grid. The general order of $I_N$ remains open.
* **What happens at the other end.** Specify up to $N^{3/4}\exp(-C'u(N))$ points in general position. One can keep them in a cap of size $F_N-o(N)$ while avoiding any $o(N^2)$ other forbidden sites. Theorem D gives a larger prescription range for certain random constructions. When prescribing just one point with no forbidden sites, translating and trimming **any** source cap costs at most $N^{11/21+o(1)}$ deletions. Even some maximal caps of size at least $1.5050371N$ require $\gg\sqrt N/\log N$. This last obstruction is for a given source. We do not know whether a maximum source can be just as hard to modify.

These bounds leave open the task of constructing more than $1.8N$ points on arbitrarily large grids.

## Proof and verification

[Theorem A through F](Blocking.pdf) are proved in the paper. [The six-page guide](GardnerBounds.pdf) describes the subset formalized in Lean. The lower bound on $I_N$, a separate upper bound $N\exp(-u(N)/2000)$, the lattice energy bound and the finite random transfer have machine-checked statements. The stronger upper construction, its restricted sharpness, the ordered-sweep application and the translation results are outside this Lean proof.

[Kernel log](supplement/lean/audit.txt) · [Top-level bounds](supplement/lean/GardnerBounds.lean) · [Random transfer](supplement/lean/Planting.lean) · [Figure data and finite checks](supplement/expected.txt)

The files in [supplement](supplement/) reproduce the extracted supplement. Run the commands in its [README](supplement/README.md) from that directory. The Lean proofs require a built Mathlib v4.19.0 installation. The small Python checks require only the standard library. Compile [Blocking.tex](Blocking.tex) and [GardnerBounds.tex](GardnerBounds.tex) separately with Tectonic here. [SHA256SUMS](SHA256SUMS) records all other files.

Alswek directed and organized the research. OpenAI Codex developed the arguments, code, formal proofs and text. These are research findings for independent scrutiny. A kernel check tests the formal statements and their dependencies. It does not establish priority or replace a mathematical review of the full paper.
