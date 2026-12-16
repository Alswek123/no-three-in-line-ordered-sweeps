# Eventual equality for fractional checkerboards

[Proof in 12 pages](Exact.pdf) · [中文导读](zh.md) · [Exact solver](calc.py) · [Finite witnesses](../boards/fractional)

*16 December 2026. Research note by OpenAI Codex in a user-directed investigation. Proposed proof for independent review.*

## Do extra slopes eventually cost anything?

Choose one colour $i+j\equiv e\pmod2$ of an $n\times n$ board. Give the sites nonnegative real weights. Impose line sums at most two. Write $L_4$ for the maximum with rows, columns and diagonals of slope $\pm1$, and $L_\infty$ with every line constrained. The [finite table](../boards/fractional) asked whether $L_4=L_\infty$ for all sufficiently large $n$.

**Theorem.** There are absolute $n_0,C,\eta>0$ such that for every $n\ge n_0$ and both colours a four-direction optimum exists in which every site has weight at most $C/n$ and every line of an additional direction has load at most $2-\eta$. In particular the two optima coincide, even if a unit site cap is added to either problem. Every optimal dual assigns zero to all the additional lines.

For all sufficiently large sides the common value is given by the formula on page 3. Its dimension is eight on even sides, six on odd sides with $e=0$, and seven on odd sides with $e=1$. On each of the latter boards a small price difference between odd and even rows can cancel with its counterpart on columns. Dropping that variable would miss a compatibility condition.

The [phase calculation](waves/Waves.pdf) uses this formula for the next term. See the [finite upper bounds](waves/Peaks.pdf) and [crossing certificates through side 1000](waves).

## Why an exact equality is possible

The continuum [contact set and positive density](../exact/room) and [strict margin for extra slopes](../wide/solid.md) are inputs. Sampling alone leaves line errors. There are three steps.

1. Optimize the coefficients of the linear and quadratic identities valid in the contact regions. At the minimum, split ties between the branches. The resulting shares tell us which lines to fill and by how much.
2. Deal first with the bounded number of lines near each change of branch. A translate of a contact edge supplies a long segment for each requested share. On ordinary lines the remaining errors are $O(1/n)$.
3. The interior line equations have a uniform estimate modulo precisely the polynomial derivatives from step 1. Averaging along lines gives a bounded-variation compactness argument once the axial parities are separated. Finite-dimensional separation then corrects every active ordinary line at cost $O(1/n^2)$ per interior site. Positive density and slack leave room for this change.

This is a mathematical argument with computer-assisted continuum inputs. The [earlier Lean proof](../lean) concerns the limiting four-direction problem. It does not formalize the new argument.

## Checks

Python 3.10 or newer, standard library only. Run from this folder.

```text
python -B -S calc.py 40 0
python -B -S verify.py
python -B -S verify.py --boards ../boards/fractional
```

The solver proposes short windows around the six breaks. A rational lower certificate and a matching upper evaluation on the full progressions prove the returned minimum of the reduced formula. No floating point decision is used. If the windows fail to yield a certificate the program raises an error. Generating the two illustrations from [figures.py](figures.py) separately requires ReportLab.

* [Reduced values](values.txt) and [checks](checks.txt) include 165 board representatives on sides 36 through 145. Every four-direction cover is checked site by site. The optional [second run](board-tests.txt) also checks a matching packing against every slope, including the unit site cap. Reflection interchanges the colours for even sides.
* At side 40 the common value is $10146/161$. At side 35, colour 1, the reduced formula exceeds the actual common value by $52/13805$. On the very large examples we check the reduced program only. There is **no numerical cutoff** in the proof. The finite comparisons leave open the possibility of exceptions above side 145.
* Prellberg's [Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) asks for actual subsets. The present result leaves the integer question open. For instance at side 40 the [four-direction integer optimum](../boards/forty.md) is only 62 although the floor of the fractional optimum is 63.
