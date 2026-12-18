# Logarithmic growth in the discrete Heilbronn triangle problem

[English paper, 13 pages](Lattice.pdf) · [LaTeX source](Lattice.tex) · [中文说明](zh.md) · [Verification record](CHECKS.md) · [Proof interfaces](STATUS.md)

Research directed by Alswek. OpenAI Codex developed the arguments, computations and text. Unrefereed research draft.

## Claim

Pick exactly $n$ sites in the grid $\{0,\ldots,n-1\}^2$ of unit spacing. Take the smallest absolute determinant of a triple of distinct chosen sites, allowing zero, and maximize over the choices. This integer $a(n)$ is twice the optimal minimum area.

The draft gives

$$
\liminf_{n\to\infty}\frac{a(n)}{\log n}
\ \ge\ \frac{245}{374}-\frac{3}{\pi^2}
\ =\ 0.35111666\ldots\ >\ \frac{7}{20}.
$$

Here $\log$ denotes the natural logarithm. It follows that no fixed integer occurs infinitely often. This contradicts the recurrence prediction recorded in the [comments of OEIS A248866](https://oeis.org/A248866/internal). The prediction does not identify the two integers. The theorem is asymptotic and gives no usable cutoff for the small tabulated values. It concerns the discrete lattice problem.

For earlier finite constructions, see [Yassir Essai, *Explicit Lower Bounds for the Discrete Heilbronn Triangle Problem*](https://github.com/axiom-archivist/heilbronn-a248866) and the associated [Palomar record PALOMAR-2026-12-06-000059, v1](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000059&version=1). Essai gives witnesses for $a(14)\ge 6$, $a(16)\ge 8$, $a(20)\ge 7$ and $a(32)\ge 7$.

## Formal proof of the recurrence question

[Logarithmic theorem](lean/HeilbronnRate.lean) · [Coordinate statement](lean/AuditRate.lean) · [Reproduction](lean/README.md) · [Replay log](lean/audit-rate.txt)

Lean 4.19.0 proves $a(n)>(\log n)/8$ for every sufficiently large $n$. This implies that no integer occurs infinitely often. A second [fixed-threshold proof](lean/Heilbronn.lean) establishes the same conclusion directly. Each statement has been checked with integer coordinates and sets of exactly $n$ sites. Neither proof assumes a result from the manuscript.

The logarithmic build checks 78 modules and replays 1,056 kernel declarations. The fixed-threshold build checks 64 modules and replays 980 declarations. The two dependency graphs overlap. Each audit checks 35 named theorems for axiom dependencies, using only subsets of `propext`, `Classical.choice` and `Quot.sound`. The optimized coefficient on page 13 of the paper remains a paper result.

## How to read the paper

- **Pages 1–3** reduce the short bound $a(n)>(\log n)/8$ to a selection lemma and elementary sums over column gaps. This bound suffices to address the prediction.
- **Pages 4–9** prove the selection lemma. A scan in a fixed order updates each affected future site only once per trial. Two capacity-one parts on each low-height line and a separation condition control the joint updates. The proof treats real witnesses shared by two future sites on page 8. Page 9 takes fixed moments before letting their order grow.
- **Pages 10–13** average the nonzero row congruences and integrate two quadratic profiles. They give successively $125/194-3/\pi^2$ and $245/374-3/\pi^2$ as lower bounds for the liminf.

The scan adapts [Thomas Prellberg's ordered construction, Theorem 2](https://arxiv.org/pdf/2612.12629v1#page=2). All estimates used for the stated bound appear in the paper itself. No external certificate, numerical optimization, or verification of a separate manuscript is needed to read the proof.

## Reproduction and limits

From this directory run the following commands with Python 3.10 or newer and Tectonic. The Python script uses the standard library. The Tectonic command assumes the relevant TeX files are cached locally.

~~~text
python -B check.py
tectonic --only-cached Lattice.tex
~~~

[The script](check.py) recomputes the rational constants, integral polynomials, sample lattice counts and local weight identities. The [verification record](CHECKS.md) lists the ranges. These finite checks leave the asymptotic and probabilistic arguments to mathematical review. The full quantitative paper awaits independent review and formalization. The Lean proofs cover the short logarithmic bound and divergence. No claim of priority is made.
