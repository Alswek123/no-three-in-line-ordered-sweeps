# Packing prescribed rows on a linear grid

[Paper · 48 pages](Rows.pdf) · [TeX](Rows.tex) · [中文导读](zh.md) · [720 sites](board.tsv) · [Lean](lean/README.md) · [Checks](checks.txt)

17 December 2026. Research draft for review. Alswek directed the project. OpenAI Codex developed the constructions, arguments, programs, Lean files and text. No claim of external verification or priority is made.

## Try the two examples first

Each site has the form $(x,p_x)$ with zero-based indices and $p_x$ of the same parity as $x$. Select as many as possible subject to capacity two on **every** straight line. The LP permits weights in $[0,1]$ with the same line capacities.

| Candidate permutation | Maximum selected | Maximum fractional weight | Most sites on a line | Evidence |
| --- | ---: | ---: | ---: | --- |
| $(0,7,4,1,6,3,2,5,8)$ | 6 | 7 | 3 | [Hand proof](Rows.pdf#page=43) and [Lean](lean/RowGap.lean) |
| [Order 720](board.tsv) | 392 | 404 | 4 | [Construction](Rows.pdf#page=45) and [exact Python check](check.py) |

The nine-site example has six triples. Hitting all six takes three deletions. In the larger example, twelve affine images of the small pattern contribute 72 or 84. Two designated sites on each of 160 further lines contribute another 320. They can all be kept together with any legal core subset. Every remaining candidate belongs to one of those lines, so replacing the designated sites cannot improve the optimum.

The enumeration through order nine considers every same-parity permutation, 3656 in total. The opposite colour follows by reflection in even order and is impossible in odd order. The first positive gap occurs at seven. The first gap of at least one occurs at nine. These minimality claims apply to one-colour permutations only.

## Reproduce the finite checks

Use Python 3.10 or newer. Keep [board.tsv](board.tsv) and [Rows.tex](Rows.tex) next to the scripts.

~~~sh
python -B -S check.py
python -B -S make720.py
~~~

* The [checker](check.py) compares integer witnesses against all subsets in small cases and matches rational LP primals with dual covers. It reconstructs every line on 720 sites without using a stored line list, checks the optima, and compares computations with the tables on pages 44 and 46. See [expected output](checks.txt).
* The optional [search](make720.py) attempts to recover the exact table using fixed seeds. This is a finite heuristic. The certificate check is independent of the search and its random sequence.
* In [board.tsv](board.tsv) the class identifies a core site, an anchor or another filling site. The last two columns are the integral witness and **twice** the fractional witness. For a core site the copy and index are both zero-based.
* [Lean instructions](lean/README.md) cover the nine-site example, a conditional transfer of the two optima under completion and local lemmas. The 720-site computation and the exhaustive enumeration are outside that replay.

## General results proposed in the paper

1. [Theorem A](Rows.pdf#page=3) selects bounded sets of correlated positions on prescribed rows. Under single-site and two-site mass caps, bounded row use, disjoint supports and a thin enough band, a deterministic polynomial-time algorithm selects one plan per slot with no unwanted nonhorizontal triples. It can exclude a fixed finite set of nonhorizontal directions. The constants are asymptotic. The paper gives the algorithm and proofs. The Python scripts only handle finite examples.
2. [Theorem B](Rows.pdf#page=4) gives NP-completeness, APX-hardness and an ETH consequence on one colour of integer grids of side linear in the number of sites. The sparse instances have all four basic projections injective, at most three sites per line and private interior blockers. Alternatively one can use complete permutations with a constant line-size bound. The restrictions are different. [Earlier work](https://arxiv.org/pdf/1508.01097#page=8) proves hardness with no four collinear.
3. [Theorem C](Rows.pdf#page=5) gives bounded-incidence gaps through a positive constant times the number of sites, even for products of line inequalities and the exact size equation. The [support bounds](Rows.pdf#page=40) specify the proof systems, the permitted numbers of factors and the characteristic caveat.
4. [The copying principle](Rows.pdf#page=42) amplifies the additive gap of any fixed rational configuration by an arbitrary integer factor while keeping the side linear. The [completion](Rows.pdf#page=31) increases both optima by exactly twice the number of protected lines.

The general results are written proofs. The geometric argument adapts [Prellberg's wavefront method](https://arxiv.org/pdf/2612.12629v1). The [earlier near-linear degree argument](../windows/Windows.pdf) and [144-point example](../cycles/Cycles.pdf) concern different regimes. All here concern prescribed candidate sets. They leave the integer maximum on an entire colour in [Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) open.
