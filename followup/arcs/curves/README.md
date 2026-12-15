# Arcs on plane curves and a four-cycle of secants

*15 December 2026. AI-generated research draft developed in a user-directed investigation. Proposed proofs for independent review. No formal verification or priority claim for the new results on curves.*

[19-page paper](Arcs-on-curves.pdf) · [中文导读](zh.md) · [Main TeX file](arcs.tex) · [References](sources.tex)

## The restricted question

[Green's Problem 68](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=33) asks whether all but $o(p)$ points of **every** arc in $\mathbb F_p^2$ lie on a cubic curve. An arc is a set with at most two points on each field line. Here we assume an equation of controlled degree. A general set of order $p$ points only has an automatic interpolation bound of order $\sqrt p$.

The proposed bound is that if the arc lies on a nonzero polynomial of degree $D$, some polynomial of degree at most three contains all but
$$
                           O(D^{7/6}p^{11/12})
$$
points, with an absolute constant. Thus $D=o(p^{1/14})$ suffices. On a single absolutely irreducible curve of degree at least four the estimate applies to the entire arc. For fixed positive density on a conic, a [separate argument](conic.tex) leaves only $p^{o(1)}$ possible exceptions anywhere in the projective plane.

## An operator bound and the geometry needed to apply it

* [Sections 2–4](geometry.tex) take four input points on $X$ and a further point on $Z$ on each consecutive chord. The two curves may coincide if their degree is at least four. For two such cycles with the first three outputs shared, the geometric generic fibre over the two remaining outputs must be integral. The delicate part is retaining connectivity after a prescribed curve cover on a closing output.
* [Section 5, Proposition 7](moments.tex) gives a square-root operator estimate for a matrix of finite-cover counts whose columns range over a curve. Off a proper exceptional set, the leading term in a column correlation has a minus sign in the cohomological trace formula. The third Gram moment over extensions forces a weight to disappear by positivity. The growth exponents of consecutive moments are half-integers. This removes a further fractional loss.
* [Uniform constants](degree.tex) follow by applying the [Wan–Zhang bounds](https://arxiv.org/abs/2501.12623) to the expanded moments after cancellations, keeping track of exponential dependence on the moment order. [Section 6](counting.tex) gives the resulting collinear triple estimate and applies it to arcs. The argument takes inspiration from [Tao's polynomial expansion method](https://arxiv.org/abs/1211.2894).

These steps are offered for mathematical scrutiny. In particular the generic fibre assertions, the passage to all extension fields and the uniform dependence on the degree require independent checking.

## Consequences for integer squares

Let $S$ be a set of sites on one colour of an $n$ by $n$ square, with no three collinear in the real plane. Impose the extra condition that its **distinct** residue pairs form an arc modulo an odd prime $p$. Allow $l$ residue pairs outside the polynomial.

| Additional hypotheses | Proposed upper bound |
|---|---|
| $p\le n$, $p\to\infty$, $D=o(p^{1/14})$, $l=o(p)$ | $n+o(n)$, sharp at $n=2p$ |
| $p\le n$, $p\to\infty$, absolutely irreducible cubic, $l=0$ | $(\alpha/2+o(1))n$ with $\alpha/2=0.7884116984\ldots$ to ten decimal places |
| $p\ge n$, $D=o(n^{1/23})$, $l=o(n)$ | $n^2/(2p)+o(n)$, sharp leading coefficient $1/2$ at $n=p$ |

[Section 7](lifts.tex) proves the first statement. [Section 8](cubic.tex) also gives $n+o(n)$ on a cubic for an ordinary square without the colour restriction. [Section 9](box.tex) treats arbitrary large primes using a quantitative translate estimate, following [Lewko](https://arxiv.org/abs/2609.27023) and [Le Quang-Ham](https://arxiv.org/abs/2609.33327). The earlier [ordinary-singularity result](https://rstation.ai/problems/no_three_in_line/papers/91) gives a useful comparison for ordinary squares at fixed degree.

These bounds concern restricted modular constructions. The [integer checkerboard problem](https://arxiv.org/pdf/2605.09215v2#page=9) allows arbitrary sets. Reduction can create collinear triples, so an upper bound here cannot be applied to every such set. In fact a [separate sweep argument](../../mono/README.md) gives a proposed unrestricted lower bound above $1.147n$ asymptotically.

## Building the paper

The TeX sources use UTF-8. To typeset the text with ordinary page numbers, run `tectonic arcs.tex` in this directory. The figure is optional. To produce the styled version, install ReportLab and pypdf for Python 3 and use the following commands.

~~~sh
python -B art.py
tectonic paper.tex
python -B art.py paper.pdf Arcs-on-curves.pdf
~~~

The first command creates the vector diagram. The third adds running heads and page numbers. Different TeX installations may give different line breaks.
