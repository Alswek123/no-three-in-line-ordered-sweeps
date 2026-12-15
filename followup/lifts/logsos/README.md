# Logarithmic-degree sums of squares for no three in line

[18-page paper](Logarithmic-degree.pdf) · [中文导读](zh.md) · [Finite identity tests](check.py) · [Checkerboard results](../../checkerboard/results.md)

Research draft, 15 December 2026. OpenAI Codex developed this argument in a user-directed investigation. This is a proposed proof for review. It has no external endorsement or end-to-end proof assistant verification.

## What the statement gives

Take any fractional solution on an arbitrary subset of the square with site masses $p_i\le C/n$ and every line sum at most two. Fix $C$ and $0<\epsilon<1/4$. For large $n$ the proposed functional realizes **all** first moments $(1-\epsilon)p_i$ exactly, through degree $2\lfloor c(C,\epsilon)\log n\rfloor$ in the sense of [Theorem 1](articlebody.tex). It satisfies the Boolean and forbidden-triple equations, and is positive on squares times products of the box and line inequalities and the chosen objective inequality. For every $0\le a_i\le1$, the same moments work for the target
$$
       \sum_i a_i x_i \ge (1-\epsilon)\sum_i a_i p_i-\epsilon n.
$$
A product can include repeated copies of that inequality, with one choice of weights in the product.

* On the full square use $p_i=2/n$. For target $(2-\delta)n$ the degree can grow proportionally to $\log n$ at each fixed $\delta>0$.
* On either colour use the [bounded optimal profile](../../checkerboard/wide/solid.md). For target $(\alpha-\delta)n$ the same degree order applies. Here $\alpha=1.5768233968738\ldots$ is the [four-direction limit](../../checkerboard/lean/README.md).
* For degree $o(\log n)$ the normalized optima tend to $2$ and $\alpha$. The proof gives no useful numerical starting size. The constant in the logarithmic degree can depend on the target loss.

The points in the underlying random sample can still have collinear triples. The moment correction changes their joint statistics. A pseudoexpectation need not be a probability distribution on legal sets. The [all-direction integer problem](https://arxiv.org/pdf/2605.09215v2#page=9) remains open here.

## Proof and review map

The starting ideas come from [Prellberg's ordered construction](https://arxiv.org/pdf/2612.12629v1#page=2), the [local sparsity argument](../../mono/local/README.md), and [rStation paper 131](https://rstation.ai/problems/no_three_in_line/papers/131) on fixed-degree sums of squares. The latter supplies the thinning strategy, including the derivative bound and the treatment of line capacities. The paper contains the estimates used here.

1. [Profile and batches](profile.tex) and [the sweep](sweep.tex) use deterministic sums in all denominators. The proof monitors two auxiliary sums on each tested line, stops before the first failure, and counts lists with disjoint witnesses to control atypical sites.
2. [Restrictions on the histories](history.tex) are hereditary. They retain almost all of every site's mass. The proof also plants a prescribed support by deleting a small number of affected sites.
3. [Insertion ratios](insertion.tex) factor in opposite directions for general small sets and for separated sets. [A divisor argument](units.tex) handles the two sites of one pair sharing an occupied neighbour. This yields simultaneous bounds with a sufficiently small exceptional probability.
4. [The weighted count](geometry.tex) saves a power of $n$ at sites determined by two conflicts. An unordered matching of the remaining pairs supplies a factorial. Without that factorial, a star with many pairs would cost too much at logarithmic degree.
5. [The moment matrix](moment.tex) uses exact intersections in Möbius inversion. [The objective](size.tex) uses separate inclusion-exclusion for the high pairs through a specified point.

## Finite checks and building

From this directory with Python 3.10 or later run the following.

~~~sh
python -B -S check.py
~~~

The first test uses a toy ten-site sweep with height one short and height two long, and checks probabilities using fractions. The other tests use an explicit signed polynomial with 884 nonzero terms on thirteen sites. The Boolean detector, derivative expansion, rooted deletion and thinning inequality can be checked directly. These are exact finite tests of selected steps. They do not check the asymptotic probability or incidence estimates.

~~~text
PASS rational trial paths and insertion 2741 505
PASS Boolean defect and exact intersections 884 3190 8192
PASS rooted deletion 106496
PASS thinning inequality on all initial supports 32768
~~~

Use `tectonic articlebody.tex` for ordinary page numbers. For styled pages install ReportLab and pypdf, then run the following.

~~~sh
tectonic paper.tex
python -B art.py paper.pdf Logarithmic-degree.pdf
~~~
