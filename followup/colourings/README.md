# Linear savings in grid list colouring

[Paper and proof](Palettes.pdf) · [TeX](Palettes.tex) · [中文导读](zh.md) · [Exact arithmetic](results.txt) · [Lean scope](lean/README.md)

18 December 2026. Research directed by Alswek. OpenAI Codex developed the mathematics, programs, formal checks and text. Draft for independent review.

## The question

An arc consists of points with no three collinear, in any direction. In the $n$ by $n$ integer grid, write $\chi_{\mathcal A}(G_n)$ for the minimum number of colours that partition the points into arcs. Dong, Lewis, Lobo, Prellberg and Wanless [ask whether the saving over $n$ is unbounded](https://github.com/donghaoxuan13818851792-code/no-three-in-line-colourings/blob/aabb55b306b6e02c1b62c4bdac3db33ae99bb2fb/paper/arxiv.tex#L2281-L2282). Their [public preprint](https://midnightdesk.com/research/the-arc-chromatic-number-of-square-grids/) gives a saving of eight for infinitely many sizes.

## Results in the draft

For each site allow a separate list of colours. Let $\chi_{\mathcal A,\ell}$ be the minimum list length for which legal choices always exist. The argument gives

$$
\limsup_{n\to\infty}\frac{\chi_{\mathcal A}(G_n)}n
\ \le\ \limsup_{n\to\infty}\frac{\chi_{\mathcal A,\ell}(G_n)}n
\ \le\ \frac{1400}{2001}<0.7 .
$$

Thus for **every sufficiently large** $n$ the saving is at least $0.3n$. In fact, for lists of size $\lfloor 0.7n\rfloor$ there are at least $n^{0.32n^2}$ distinct legal assignments. These need not be optimal colourings. The exact asymptotic constant remains open.

The answer uses no optimized table of directions or numerical search. A constant profile alone gives an asymptotic ratio at most $0.8$, enough for unbounded savings. The cubic profiles improve the ratio.

## Reading the proof

* Pages 3–8 state the transfer theorem and verify two complementary column scans. The coefficient of log $n$ in the risk is bounded by $0.998992$.
* Pages 9–17 adapt [Prellberg's discrete wavefront proof](https://arxiv.org/pdf/2612.12629v1#page=2) to changing inputs. The output for one colour has exact site probabilities, simultaneous inclusion bounds and an estimate used for counting.
* Pages 18–23 randomly assign each colour a role, then use one arc at a time. The division by remaining target mass is important. Pair counts have small nonzero drift.
* Pages 24–25 complete the uncoloured sites from a separate reserve. The same argument works on subboards.
* Pages 26–29 count distinct outputs by grouping all paths leading to a given assignment. Page 29 also gives the short constant-profile alternative.
* Pages 30–32 record formal coverage, tests, attribution and related questions.

This answers a **colouring question**. It does not settle [checkerboard Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) about maximizing the number of points in one arc on a prescribed parity.

## Verification

Use Python 3.10 or later in this folder.

~~~sh
python -B -S verify.py
~~~

This reruns [exact.py](exact.py) and checks the output against the transcript. It needs only the standard library. Optional artwork regeneration uses ReportLab with `python -B figures.py`. The figures are illustrative. To typeset the paper with Tectonic run `tectonic Palettes.tex`.

The [Lean project](lean/README.md) checks exact finite-board risk and load inequalities, reserve completion, the counting integral, some finite probability estimates and conditional implications. In particular the linear savings theorem in Lean assumes the preparation statement `PaletteTransfer`. **The entire probabilistic transfer has not been formalized.** The full proof in the PDF is offered for mathematical review.

The SHA256SUMS manifest covers the source files in this directory and its subdirectories, excluding the manifest itself.
