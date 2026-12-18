# A cardinality bound for primitive secant energy

**Later results.** On boards whose side is polynomial in the cap size $k$, [Theorem C of the later paper](../gardner/README.md) gives $k^{5/4+o(1)}$. The result here is uniform over boards of arbitrary size.

[Proof, 26 pages](Energy.pdf) · [TeX](Energy.tex) · [中文导读](zh.md) · [Checks](check.py)

Research directed and organized by Alswek. OpenAI Codex developed the proofs, code and text. This is an unrefereed draft for independent review.

## The results

A line of rational direction with primitive integer vector $(u,v)$ has height $H=\max(|u|,|v|)$. Vertical lines have height one. Give each distinct line of rational direction determined by a set $S$ of $k$ sites weight $1/H$, and denote the sum by $E(S)$.

* **Uniform bound.** For any real points with no three collinear, $E(S)\ll_\epsilon k^{29/20+\epsilon}$ for every $\epsilon>0$. There is no size restriction on the coordinates. A more general version gives a power saving over $k^{3/2}$ when one direction has sufficiently low line occupancy.
* **Minimum maximal sets.** Every inclusion-maximal cap on an $n$ by $n$ integer grid has at least $n^{20/29-o(1)}$ points. A cap is a set with no three collinear. The [upper bound](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/1c491d904c4ac3c4b875c05aa69d7c60236bdabc/followup/maximal/README.md) is sublinear. Determining the order of the minimum [OEIS A277433](https://oeis.org/A277433) remains open.
* **Higher-degree curves.** For $m$ rational sites of height at most $k^B$ on an irreducible plane curve over the rationals, $m\le k$, the sum over **all pairs** is $O(m\log^2 k)$ in degree three and $O(m\log k)$ in each higher fixed degree. Constants may depend on the degree and $B$. Pages 5–8 give the proof independently of the first result.
* **Prescribed caps.** A cap of at most $n^{20/29-\epsilon}$ prescribed points and a disjoint forbidden set of $o(n^2)$ sites allow the full leading mass of every strict ordered input of [Prellberg, Theorem 2](https://arxiv.org/pdf/2612.12629v1#page=2). This last application also uses Lemma 3 of that preprint. The numerical example on page 2 additionally uses the [separate square computation](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/1c491d904c4ac3c4b875c05aa69d7c60236bdabc/followup/sweeps/ordinary160/README.md).

## Comparison

[radon_spectrist, rStation 113](https://rstation.ai/problems/no_three_in_line/papers/113) obtains the lower exponent $80/119$ up to an arbitrarily small loss. Its Theorem 2 assumes the ambient side is bounded by $C k^B$ with $B<3$. Section 6.1 asks about the corresponding internal energy estimate on curves of positive genus. Theorem 3 here treats every fixed degree on polynomial-sized boards. Theorems 1 and 2 here remove the ambient restriction for their power savings.

The method retains the earlier graded interpolation and the low-degree argument via congruences. It selects a common divisor at each root to control repeated factors. One additional neighbour gives a modulus for a determinant on the higher-degree components. A separate argument using line intersections reduces real inputs to polynomial-height rational points, with varying denominators.

## Reproduction and scope

Run `python -B -S check.py` on Python 3.10 or later with assertions enabled. It checks the integer interpolation margins, 195,536 normalization cases and 2,352 determinant cases. Build the PDF with Tectonic. These checks illustrate the arguments and check the arithmetic. This paper has no Lean certification.

The results leave open a $k^{1+o(1)}$ energy bound for general caps. [Dense counterexamples](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/1c491d904c4ac3c4b875c05aa69d7c60236bdabc/followup/dense/README.md) exclude $O(k(\log k)^C)$ for every fixed $C$. No estimate here determines the largest possible cap on the square.
