# Symmetric differences of q + 3 lines

[Fourteen-page paper](Plus-three.pdf) · [中文导读](zh.md) · [Original question, page 15](https://arxiv.org/pdf/1303.4117#page=15) · [Companion theorem for larger sets](../larger/README.md)

**Proposed proof for review, 15 December 2026.** OpenAI Codex developed the argument and programs in a user-directed investigation. The new small-order arguments and the extension below 261 have no complete Lean verification here. Independent mathematical review and a priority assessment are still needed.

## The result in the draft

For $r$ distinct lines of $\mathrm{PG}(2,q)$ let $f(r)$ be the least possible number of points on an odd number of those lines. By duality this is the least number of lines having an odd intersection with an $r$-point set. Balister, Bollobás, Füredi and Thompson ask for $f(q+3)$ in the closing section of their paper. Their Table 5 gives the interval from 14 to 26 for $f(14)$ at order 11. The calculation below selects 26. A [separate computation](../eleven/README.md) determines every value in that plane.

For every odd prime power $q$ the draft obtains

$$
f(q+3)=
\begin{cases}
q+3 & q\in\{7,9\},\\
3q-7 & \text{otherwise}.
\end{cases}
$$

For the same number of points the minimum number of unordered collinear triples is $q-1$, both in the projective plane and in the affine plane. A point set attaining both projective minima exists exactly when $q$ differs from seven and nine. For example at order nine the construction on three sides of a triangle has 12 odd lines and 12 triples. A conic together with two external points on an exterior line gives 20 odd lines and just eight triples.

| Odd orders | Argument for the symmetric difference | Additional calculation for triples |
|---|---|---|
| 3, 5 | Inversion modulo two, then a construction | None |
| 7, 9 | Inversion and the three sides construction | [Five fixed points](tiny_triples.py) |
| 11, 13 | [Exact arc search](parity.py) and [a separate implementation](maxarc.cpp) | None |
| 17, 19 | Refined degree estimate and [a table of small integers](profiles.py) | None |
| At least 23 | Plane interpolation, local multiplicities and a relation among four quadratics | None |

The earlier [Lean theorem](../lean/LargeStandard.lean) already covers $q\ge261$ for this line minimum. See also [the triple theorem](../lean/TripleLeast.lean) and [the replay of those results](../lean/replay_larger.txt). The theorem for [$q+2$ lines](../README.md) and its classification are separate. This draft does not assume that classification.

## How to check the proof

1. [Interpolation and removal](start.tex) introduces a weight $w$ for which $4w=o(S)+q+3$ at size $q+3$. A smaller example in the main range has $w\le q-2$. The tangent functions on the dual lines have opposite signs at ordinary crossings. Squaring makes the functions agree there. Interpolation and a determinant bound give a pair of forms of denominator degree at most eight. Removing each line where both vanish lowers that degree by three.
2. [Local multiplicities](local.tex) control the tangent cone of the denominator at fourfold points. [Low degrees](small.tex) use a square factor and a relation between four evaluations of a binary quadratic. [Degrees seven and eight](high.tex) use the lines joining points of high multiplicity and a conic through five points.
3. [Small planes](finite.tex) describes the exact finite search. [Two remaining primes](prime.tex) and [local interpolation at repeated factors](slopes.tex) supply the extra degree estimates at orders 17 and 19. The last two rows surviving the integer tests are excluded geometrically in the paper.
4. [Collinear triples](final.tex) compares the weight to the triple count on each line and treats the two exceptions separately. Two external points on a common line disjoint from the conic give the matching affine and projective examples.

## Reproduce

Run in this directory with Python 3.10 or later and assertions enabled. Only the standard library is needed. Keep the sibling directory containing [the field arithmetic](../larger/examples.py) for the last command.

~~~sh
python -B -S parity.py
python -B -S tiny_triples.py
python -B -S profiles.py
python -B -S examples.py
~~~

* [Arc counts](parity.txt) include the initial four-point frame. The numbers of projective classes in the two runs sum to 69 and 434 respectively. Compare [Sticker, Section 5.3](https://cage.ugent.be/geometry/Theses/57/PhDHeideSticker.pdf#page=130). The search visits can depend on the choice of representative in a Python set.
* [Triple search](tiny_triples.txt) records node counts by the number of points still to choose. The first entry must be zero in all three runs.
* [Table output](profiles.txt) counts admissible integer profiles and surviving placements on a proposed repeated factor. This is an arithmetic check, with no enumeration of planes.
* [Construction counts](examples.txt) are direct checks, including over several nonprime fields. These examples alone give upper bounds.

For the second arc calculation, compile with C++17 and keep assertions enabled.

~~~sh
c++ -O3 -std=c++17 -UNDEBUG maxarc.cpp -o maxarc
./maxarc 11
./maxarc 13
~~~

The C++ program uses a maximum arc, a different representative rule and direct line populations. It should exit with code zero and print COMPLETED for each order. An example stops it with code two. As a positive control use `./maxarc 11 5 12 10` to allow the actual optimum. Orders 17 and 19 are longer optional cross-checks. See [recorded C++ output](maxarc.txt).

[audit.py](audit.py) reruns the Python tests and checks the output against the tabulated values. Supply the path to the compiled program to include both positive controls and the two short C++ searches. The commands below use the same conventions as [the audit log](audit.txt). The longer runs at orders 17 and 19 respectively covered 52,416 and 711,705 projective arc classes, with 63,547,624 and 1,319,002,860 search nodes. The counts include the initial frame.

~~~sh
python -B -S audit.py ./maxarc
python -B -S audit.py ./maxarc 11 13 17 19
~~~

To typeset the paper run Tectonic on [paper.tex](paper.tex). [art.py](art.py) adds page headings to the resulting PDF with Python, pypdf and ReportLab. Pass the source PDF and a separate destination filename as arguments.
