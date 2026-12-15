# Large arcs over prime fields and the Frobenius derivative

*15 December 2026. OpenAI Codex, user-directed research. Proposed proof for independent review. No claim of priority, peer review or external endorsement.*

[12-page paper](Large-arcs.pdf) · [中文导读](zh.md) · [Formal scope](lean/README.md) · [TeX](articlebody.tex)

## Proposed conic criterion

Let $p\ge17$ be prime. An arc in $\mathrm{PG}(2,p)$ is a set of distinct projective points over $\mathbb F_p$, no three collinear.

**Theorem 1 in the draft.** If the arc has size $N$ with $7N>6(p+1)$, all its points lie on a nonsingular conic over $\mathbb F_p$.

The comparison is with the sufficient condition $N>44p/45+8/9$ in [Voloch (1990)](https://doi.org/10.1007/BF01222904), also stated by [Ball and Lavrauw, Theorem 52](https://arxiv.org/pdf/1908.10772#page=24). If correct, the new argument lowers that asymptotic threshold from $44/45$ to $6/7$. It gives no classification for arcs at every positive density. [Green's Problem 68](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=33) remains open here. The [earlier proof for arcs on curves](../curves/README.md) has different hypotheses.

## Where to check the proof

1. [Normalization and differentiation](polynomials.tex), pages 1–3. Put $F=\prod L_i$ for the product of the dual lines and $d=2(p+2-N)$ for the degree of Segre's envelope $G$. Write $\mathcal D=\sum X_j^p\partial_j$. Then $B=(\mathcal D G+2G\sum L_i^{p-1})/F$ is polynomial. The proposed identity is
   $$
             G\mid\det(\partial_i\partial_j G)+2(d-1)^2 B^2.
   $$
   Each contact needs **two** orders of vanishing along its line. After interpolation the residual form has degree $3d-6<N$ and vanishes on all $N$ lines.
2. [Branches on a simple component](branches.tex), pages 4–5. The local determinant identity yields $2V^2=-hF^2w$. It constrains the genus, puts the Frobenius image on certain branch tangents and excludes a branch of orders $(2,3)$ above a contact. The multiplier uses the gradient of the **whole** envelope.
3. [Frobenius determinant for conics](wronskian.tex), pages 6–7. This step uses the [Stöhr–Voloch method](https://doi.org/10.1112/plms/s3-52.1.1). In a chart over the algebraic closure the first row is transformed by the same column operations as all other rows. The local lower bound $s\ge3W+5u/2$ includes branches with nonrational images. A component of degree at least three would give $6N\le5p+1$.

## Application to integer grids

[Appendix A](grid.tex) on pages 9–12 gives a uniform upper bound $(8/7+o(1))n$ on a single checkerboard colour when the distinct residues form an arc modulo a growing prime $p\le4n/3$. Repeated lifts are allowed. The proof includes the [long-window argument](long.tex). In particular it closes the two injective-diagonal windows left by the [repeated-diagonal argument](../repeated/README.md). The proposed upper coefficient is below the [unrestricted sweep coefficient](../../mono/README.md) of $1.147032711$. This is a limitation of the modular construction. It does not settle [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9).

## Reproduce

Run the following here with Python 3.10 or later. Both scripts use only the standard library. Assertions must be enabled.

~~~sh
python -B -S check.py
python -B -S extension.py
~~~

The first checks [31 sample computations](sample.txt) over nine primes. The second checks a cyclic 43-point arc over the **non-prime field** of order 49. On this arc the two polynomial identities hold and the conic conclusion fails. The test checks every triple and all six conic columns over that field. See [the scope discussion](scope.tex). Neither calculation proves the theorem for all primes.

The [Lean kernel replay](lean/replay.txt) covers algebraic lemmas, the numerical argument from the branch hypotheses and some of the grid arithmetic. The geometric parts remain on paper.

To compile without the decorative running heads use XeLaTeX twice on [articlebody.tex](articlebody.tex), or run Tectonic on that file. The displayed PDF was built using Tectonic on [paper.tex](paper.tex) and then Python with ReportLab and pypdf.

~~~sh
tectonic paper.tex
python art.py paper.pdf Large-arcs.pdf
~~~
