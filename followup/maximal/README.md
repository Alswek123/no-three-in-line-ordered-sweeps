# Sublinear maximal caps on the ordinary square lattice

**Later results.** The [joint treatment of small maximal caps and prescribed points](../gardner/README.md) improves the sublinear upper bound to $N(\log N)^C/\Delta(\sqrt N)$ and gives a lower bound $N^{4/5-o(1)}$. The present paper records the earlier construction.

[Proof, 14 pages](Maximal.pdf) · [TeX](Maximal.tex) · [中文导读](zh.md) · [Finite checks](check.py)

Research directed and organized by Alswek. OpenAI Codex developed the arguments, computations and text. This is an unrefereed draft for independent review.

## Result

On the ordinary $n$ by $n$ integer square a cap is a set with no three collinear points. It is maximal when adding any other site creates such a triple. Write $I_n$ for the **smallest** size of a maximal cap. This is [Gardner's all-slopes problem, OEIS A277433](https://oeis.org/A277433).

The draft gives, for each fixed $0<b<(\log2)/3$ and all sufficiently large $n$,

$$
 I_n\le n\exp\left(-b\frac{\log n}{\log\log n}\right).
$$

In particular $I_n=o(n/(\log n)^A)$ for every fixed $A>0$. The proof using the classical Weil bound allows any $b$ below $0.231049\ldots$. The elementary fourth-moment argument on page 14 already gives $b=0.18$. Page 13 gives a deterministic polynomial-time construction. The running time is large and no practical threshold is asserted.

Compare [Aichholzer, Eppstein and Hainzl](https://arxiv.org/abs/2203.13170), the upper bound below $1.971n$ in [rStation 108](https://rstation.ai/problems/no_three_in_line/papers/108), and the lower estimate for $I_n$ in [rStation 113](https://rstation.ai/problems/no_three_in_line/papers/113). The order of growth remains undetermined. The maximum possible number of points in a cap is a different quantity.

## Where coverage comes from

The construction puts a cap of centres above each residue of a short parabolic arc. Three disjoint sets of modular slopes exclude all collinear triples, even when different labels use different centre sets.

- For a site off the first parabola modulo the prime, pairs of labels satisfying a modular hyperbola equation provide many potential secants. Divisors of the stretch make many primitive steps short. A second moment bound turns this into a positive probability that a whole group hits the site.
- A site reducing to the parabola needs a different argument. Two points above the **same** first label can cover it. A small family of rescalings provides many distinct parallel lines in an appropriate direction, and translating them together gives disjoint successful choices.
- The uncovered sites are confined to a small number of columns. Every extension can add at most two points per such column.

The [two-level precursor](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/4dec573d40a0097b283ce92aee9e2524e1acd00d/followup/dense/Dense.pdf) has large energy. Its multiplicity count alone does not imply coverage. This proof uses physical lines in the ordinary board, including a uniform estimate near all four corners.

## Checks

Run `python -B -S check.py` with Python 3.10 or later, assertions enabled. Compile the TeX file with Tectonic.

The program directly checks 4,715,876 pairs of sites across three small three-level examples, inverse-graph counts at four primes, 1,034,004 residue indices in the multiplier test, and 17,889 line-count cases. The small examples illustrate the separate ingredients. They are not implementations at the asymptotic cutoff. The full theorem is a mathematical proof for review.
