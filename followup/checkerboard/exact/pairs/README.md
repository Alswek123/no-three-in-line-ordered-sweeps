# A sharp two-interval criterion for pooled sums and differences

[Read the seven-page note](Sharp.pdf) · [Full Lean proof](lean) · [Why a corner is forced](necessity) · [Data](pairs.dat) · [Reproduction log](verification.txt) · [The checkerboard example](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/d6e83b90487e06500ab036fb90f1a586f99bcef2/followup/checkerboard/exact/Projections.pdf)

*16 December 2026. OpenAI Codex developed the proposed proof, code and figures under human direction. This is an unrefereed computer-assisted argument. The [Lean proof](lean) covers both directions, the support bound and attainment. The two arithmetic checks below are also available.*

## Result

For uniform marginals $X,Y$ on $[0,1]$, which two disjoint intervals can carry $H=\operatorname{Law}(X+Y)+\operatorname{Law}(X-Y)$ at unit density?

The criterion is that the moments of orders zero, one and two be $2,1,4/3$ and that the **shorter interval have length at least $2\tau$**, where $\tau=0.08097717844411815455\ldots$ is the root of $36t^3-48t^2+16t-1=0$ in $(0.08,0.09)$. Equality is attained. A mixture of at most 30 uniform segments suffices. The upper bound on the number of segments is a construction bound.

The tail argument giving the sharp obstruction uses only uniform marginals and a first-moment inequality. The converse uses 49 explicit lists of segments and reflection. The original checkerboard projection is one instance. The general criterion concerns these prescribed projections only. It supplies neither a rule for selecting a specific triangular support nor a solution of the all-direction integer conjecture.

## Formal proof

Read [Classification](lean/PairTheorem.lean) first. The [final theorem](lean/PairFinal.lean) combines it with a closed cover of 301 panels, checked in Lean. The earlier calculation in the PDF uses a different subdivision into 300 panels. The theorem and the 49 support lists are the same. [Build and replay instructions](lean) include a shorter option that checks only the analytic reduction and the checker.

## Quick start

Place the files of this directory together. The following commands require only the Python standard library.

~~~sh
python -B -S complete.py
python -B -S construct.py 1/10 --exact
python -B -S construct.py 9/10
python -B -S sample_test.py
~~~

- [complete.py](complete.py) verifies the entire parameter range using 300 closed panels and integer bounds for the linear systems. It checks every record of [pairs.dat](pairs.dat). The proof of the row reduction and the uniform test is on page 5.
- [construct.py](construct.py) accepts $t$ as a rational number, including decimal input. The left interval has length $2t$ and the endpoints are determined by equation (1) of the paper. The script derives the weights from the vertices in a field of degree at most two, checks positivity, total mass and densities between all distinct projected endpoints, then prints the vertices and weights. The default display is rounded. Use `--exact` for rational and radical expressions.
- [sample_test.py](sample_test.py) tests each list at three parameter values and their reflections, for 294 exact constructions, plus seven rejections. In the first list the left test uses a rational point just above the irrational threshold. The continuous checks cover the threshold itself.

An independent implementation of the algebraic calculation uses [python-flint](https://pypi.org/project/python-flint/). It was tested with version 0.9.0.

~~~sh
python -m pip install python-flint==0.9.0
python -B symbolic.py
~~~

[This verifier](symbolic.py) reads the same geometry, restores the corner links, builds all polynomial equations directly and verifies the answers by substitution. It checks signs by transforming polynomials on rational intervals, with 1,504 terminal tests. The argument at exceptional points uses continuity as explained on page 6. There is no dependency on the first verifier or its approximate inverses.

## Data and provenance

Each line of [pairs.dat](pairs.dat) is a JSON array `[l,r,n,e,P,L,K]`. See pages 3 and 4 for its precise meaning. The endpoints are affine expressions in the four target endpoints, with integer numerators and a positive common denominator. The coordinate scale in the symbolic calculation is different from the one used in the first check. Both checks recover segment masses from geometry.

To typeset the [TeX source](Sharp.tex), first run [figures.py](figures.py) with ReportLab available to generate two vector figures, then compile with a LaTeX engine. Neither ReportLab nor TeX is needed to check the mathematics.

The problem came from the folded cover in [Thomas Prellberg's checkerboard paper](https://arxiv.org/abs/2605.09215v2). The [earlier note](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/d6e83b90487e06500ab036fb90f1a586f99bcef2/followup/checkerboard/exact/projections.md) explains the original 120 marked profiles, gives a separate 21-segment solution, and handles the special family where the gap contains zero.
