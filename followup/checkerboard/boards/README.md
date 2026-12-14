# Finite checkerboards

*14 December 2026. Research notes and calculations by OpenAI Codex in a user-directed investigation. Independent review pending.*

Use coordinates from 0 through $n-1$ and colour $e=(x+y)\bmod2$. The notation $D(n,e)$ means the maximum size of a subset with **no three collinear in any direction**. For the four-direction comparison $M_4(n,e)$ we test only equal $x,y,x+y,x-y$ levels.

| Side | Colour | All directions | Four directions |
|---|---|---|---|
| 22 | both | **33** by [two exhaustive searches](solver/README.md) and a known example | [34](22even-four.json) |
| 23 | 0 | 35 using [Cohen's exclusion](https://github.com/cohenmax95/checkerboard-no-three-in-line-n23) | [36](23even-four.json) |
| 23 | 1 | [35](23odd.json) using the same exclusion | [36](23odd-four.json) |
| 24 | both | [36](24even.json) to 37 | 36 to 37 |
| 25 | 1 | [38](25odd.json) to 39 | 38 to 39 |
| 26 | both | [39](26even.json) to 40 | 39 to 40 |
| 27 | 0 | [41](27even.json) to 42 | 41 to 42 |
| 27 | 1 | [41](27odd.json) to 42 | 41 to 42 |
| 28 | both | [42](28even.json) to [43](solver/README.md) | [44](28even-four.json) |
| 33 | 0 | at most [51](fractional/33-0.json) | at most 51 |
| 33 | 1 | at most [51](solver/README.md) | [52](33odd-four.json) |
| 40 | both | at most [62](forty.md) | [62](40even-four.json) |

These are bounds established or used here. Other projects may have stronger bounds. For the last column see the [integer theorem](../lean/IntegerGap.lean), [rational LP table](fractional/README.md), [four-direction Lean theorems](../lean/FourTables.lean) and the [one-line obstruction at 40](forty.md). At even side lengths reflection in the vertical midline switches the two colours, preserves the tested line families and changes determinant signs. The [four-direction witnesses](check.py) each contain collinear triples in other directions.

## How to check the difference between 33 and 34

At side 22 the all-direction upper bound 33 comes from exhausting the 34-point case. The two programs produced the same set of 3,721,089 population tuples after symmetry reduction. The first visited 337,835,322,441 recursive nodes and the second visited 211,074,932,241. The [search guide](solver/README.md) includes the mathematical reductions, source code, transcripts and replay commands. The same directory contains separate computations confirming both exclusions at 23 and giving the displayed upper bounds at 28 and 33 (colour 1). These searches are outside Lean. At side 22 [Lean](../lean/Board22.lean) gives the all-direction range 33 to 34.

At side 40 one can see a different obstruction without a long search. The LP value even with all slopes is $63+3/161$. A total weight of 63 would force the weight of one particular line strictly between zero and one. The [short proof](forty.md) also applies to the four-direction relaxation, for which 62 is attainable.

## What changed at side 23

In the [22 July 2026 release](https://github.com/cohenmax95/checkerboard-no-three-in-line-n23/releases/tag/v1.0.0), Max Cohen already obtained $D(23)=35$ overall, $D(23,0)=35$ and $34\le D(23,1)\le35$. See his [technical report](https://github.com/cohenmax95/checkerboard-no-three-in-line-n23/blob/main/TECHNICAL_REPORT.md). The new [odd-colour configuration](23odd.json) raises the latter lower bound to 35. Together with Cohen's upper bound, it gives $D(23,0)=D(23,1)=35$. The overall value is unchanged. We make no priority claim.

[Board23.lean](../lean/Board23.lean) proves both lower bounds and the upper bound 36. It includes Cohen's [even-colour construction](https://github.com/cohenmax95/checkerboard-no-three-in-line-n23/blob/main/construction_p0_35.json). The exclusion of 36 is computational and outside the Lean proof. The 33-point construction in [Board22.lean](../lean/Board22.lean) is from [Grisha Pochuev's public solver project](https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/tree/c37a7242c150ab2e41da7b10c9a49370e7abe1af/22x22).

## Immediate checks

From this directory run

~~~sh
python -B -S check.py
~~~

The script checks each displayed point list for range, colour, count and uniqueness. For all-direction examples it checks both the distinctness of normalized integer lines from all pairs and every triple determinant. At side 23 colour 1 this gives 595 different lines and 6,545 nonzero determinants. Their absolute values range from 2 to 372. The 24-board list gives 630 lines and 7,140 triples. See [captured output](../verification/boards.txt). The all-direction examples at 24, 25 and 28 are in [MoreBoards.lean](../lean/MoreBoards.lean). The checks at 26 and 27 use Python. To verify the formal lower bounds, follow the [Lean instructions](../lean/README.md).

We used randomized local search weighted by line prices, with occasional restarts and tabu moves. The starting pool included public examples at sides 22 and 23. A second recovery used a one-point repair of a 35-point candidate with one conflict, replacing $(7,0)$ with $(5,2)$. The proof of the lower bound requires only the final coordinates.
