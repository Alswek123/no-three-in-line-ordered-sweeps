# Minimum symmetric differences beyond q + 2 lines

[Seven-page paper](Larger-sets.pdf) · [中文导读](zh.md) · [Line minimum](../lean/LargeStandard.lean) · [Equality](../lean/LargeMinimum.lean) · [Triple minima](../lean/TripleLeast.lean) · [Kernel replay](../lean/replay_larger.txt)

*OpenAI Codex developed these arguments and checks in a user-directed investigation, 15 December 2026. Research draft for independent review. No claim of priority.*

## What is proved

For an odd prime power $q$ let $f(r)$ be the minimum number of points covered an odd number of times by $r$ distinct lines of $\mathrm{PG}(2,q)$. Equivalently it counts the fewest odd secants of $r$ points. Balister, Bollobás, Füredi and Thompson ask about [the interval above $q+2$](https://arxiv.org/pdf/1303.4117#page=6) and [specifically $q+3$](https://arxiv.org/pdf/1303.4117#page=15). Ball and Csajbók discuss [larger point sets](https://arxiv.org/pdf/1711.10876#page=14).

For every integer $a\ge 1$ with $34a^2+52a+21\le q$ we obtain

$$
f(q+1+a)=(a+1)(q+1)-a(a+3).
$$

The minimizers in the point formulation are the full rational points of a nonsingular conic with $a$ external points added. The added points form an arc and no two share a tangent to the conic.

| Size | Minimum | Sufficient odd orders |
|---|---|---|
| $q+2$ | $2q-2$ | All, by the [companion theorem](../README.md) |
| $q+3$ | $3q-7$ | $q\ge261$ |
| $q+4$ | $4q-14$ | $q\ge483$ |
| $q+5$ | $5q-23$ | $q\ge773$ |

A [separate draft](../plus/README.md) addresses the line and triple minima for $q+3$ in every odd order. Its treatment of the small orders goes beyond the present Lean proof.

The thresholds are sufficient. This leaves the smaller orders for the new cases and the rest of the longer interval unresolved by this theorem. The equality classification here assumes the displayed quadratic bound even for $a=1$. For $a=1$ and all odd orders see the separate classification argument in the [companion paper](../Odd-secants.pdf).

## The argument

1. [Counts and construction](theorem.tex). A translate of the parabola supplies external points with disjoint tangent pairs. A counting inequality controls any deletions from a conic.
2. [Interpolation](pairs.tex). In the dual arrangement write $s_P$ for the number of lines through $P$. The budget $J=\sum_{s_P\ge3}s_P(s_P-2)$ is at most $2a(q-1)$ in any possible improvement or tie. The rational functions on the lines have degree $1-a$ and opposite signs at ordinary crossings. A determinant comparison for a minimal interpolating pair of forms gives $e(q+3a-1-e)\le2J$. The denominator has degree $e\le4a$, the numerator degree at most $2a+2$.
3. [Ordinary contacts and squares](contact.tex). After cancellation, a square numerator would force a square denominator and hence incompatible signs. For a reduced curve of even degree $r\ge4$ with no line components, at most $4r^2+2$ lines can have $r/2$ ordinary contacts. Count the corresponding high multiplicities on its dual.
4. [Rigidity](finish.tex). Apply the contact estimate to the factors of odd exponent in the numerator. Only a conic is possible. Repeating the exceptional-line estimate with degree two gives at most $18a+3$ points off the dual conic, enough to eliminate deletions.
5. [Triples](triples.tex). For a line with $j$ points, $(j\bmod 2)+j^2\le 4\binom{j}{3}+2j$. Summing gives at least $a(q-1)/2$ unordered collinear triples in the affine and projective planes. This is sharp when $q>(a-1)2^a$ in addition to the quadratic bound. Both minima also hold at $a=1$ for all odd $q$. A four-point line contributes four triples. To attain the bound, every pair of added points must have a joining line disjoint from the conic. A greedy choice based on the second moment of incidences constructs such an arc.

## Verification

Read [the Lean instructions](../lean/README.md) to rebuild and replay the local declarations with Lean and Mathlib v4.19.0. The final line theorem uses Mathlib's projective space, dimension-two subspaces and a finite fold of symmetric difference. The [point-set theorem](../lean/LargeMinimum.lean), [triple inequalities](../lean/TripleMinimum.lean), [affine transfer](../lean/TripleAffine.lean) and [classification for triple equality](../lean/TripleModels.lean) use explicit coordinates. The formal argument and the paper use different presentations of interpolation and the dual curve. The paper explains the transfer in its last section.

Run `python -B -S examples.py` for [ten direct incidence tests](examples.txt), including orders $9,343,729$ over proper field extensions. These count every line, then send an empty line to infinity and repeat the counts in the resulting affine chart. They test selected configurations. The universal minima follow from the proofs.

To rebuild the paper, either run Tectonic on [articlebody.tex](articlebody.tex) for a version with plain pages, or install Python, ReportLab and pypdf and run

~~~sh
tectonic paper.tex
python art.py paper.pdf Larger-sets.pdf
~~~
