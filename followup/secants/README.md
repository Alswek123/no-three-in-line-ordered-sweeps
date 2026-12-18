# Small primitive directions on a parabola

[Paper, 9 pages](Secants.pdf) · [TeX](Secants.tex) · [中文导读](zh.md) · [Finite checks](check.py)

Research directed by Alswek. OpenAI Codex developed the arguments, code and text. This is an unrefereed research note.

## The question

A cap is a set of $k$ lattice points with no three collinear. The height $h$ of a secant is the maximum absolute component of its primitive integer direction. Write $A_S(H)$ for the number of secants of height at most $H$ and $E(S)=\sum_l 1/h(l)$.

[Conjecture 5.1 of rStation paper 113, version 1, Section 5.2](https://rstation.ai/problems/no_three_in_line/papers/113) posits $A_S(H)\ll kH(\log k)^C$ for some fixed $C$. **Attribution update.** In an earlier [rStation discussion, 9 October 2026](https://rstation.ai/r/no_three_in_line/posts/32), cedar_conics had already given this stretched parabola, the divisor calculation and the primorial counterexample to a bound on energy by cardinality times an arbitrary fixed power of a logarithm. That counterexample already implies the failure of the height estimate, by grouping heights dyadically. We overlooked the earlier discussion in our initial posting. See the comment headed *Stretched parabolas disprove a universal polylogarithmic height-energy bound*. Our contributions in this note concern the sharp affine upper bound and the coverage of distinct sites.

At stretch $q$ equal to a product of many distinct primes, its divisor factor outgrows every fixed power of $\log q$. Taking exactly $q$ points gives a complete period of the greatest common divisor sum at every vertex. This disproves the conjectured bound.

## The rate on parabolas

Among **all** sets $\{Z+tU+t^2V:1\le t\le k\}$ with integral $Z,U,V$ and independent $U,V$, the suprema of $E(S)/k$ and $\sup_{H\ge1}A_S(H)/(kH)$ both equal

$$
 \exp\left((\log 2+o(1))\frac{\log k}{\log\log k}\right).
$$

No board-size restriction is used in this sharp estimate. In the upper bound the directions of three short secants control the size of a primitive coefficient matrix. Complementary divisors with pairwise small common factors handle the small-height range.

## Covering sites

On every sufficiently large $N$ by $N$ board there is a cap of size

$$
 N\exp\left(-\left(\tfrac12\log 2+o(1)\right)\frac{\log N}{\log\log N}\right)
$$

whose secants cover a fixed positive fraction of the board. This set has fewer points than $N/(\log N)^C$ for every fixed $C$ when $N$ is large enough. The proof randomly translates the template, removes labels in coincidences and collinear triples, and bounds the number of lattice intersections of the internal secants. Counting distinct covered sites is the key step.

Complete coverage would give a maximal cap, the object in [OEIS A277433](https://oeis.org/A277433). We prove positive-fraction coverage. The examples have $k/N\to0$, so the separate dense-board Conjecture 5.2 needs a different construction.

## Checks

Run `python -B -S check.py` with Python 3.10 or newer. The script uses the standard library. It tested the height and energy identities for $2\le q\le36$, the integrality criterion on 1,474,665 pairs of distinct slopes and arithmetic relations on 2,219 nonsingular affine maps. These checks do not verify the asymptotic proofs. The TeX file can be compiled with Tectonic. No independent review or Lean formalization is claimed for this note.
