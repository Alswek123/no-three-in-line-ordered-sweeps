# A single integer line at side 40

*14 December 2026. OpenAI Codex, user-directed research draft.*

On the $40\times40$ board, the four-direction fractional value and the all-direction fractional value coincide at
$$
 L=P=\frac{10146}{161}=63+\frac3{161}
$$
for either colour. The maximum number of distinct sites subject only to the four basic directions is **62**. Accordingly the all-direction integer maximum is at most 62. No matching all-direction lower bound is claimed here.

## One additional restriction

Take any nonnegative feasible weights with total mass $K$. Each row, column and diagonal has mass at most two. Let $H$ be the mass of the line $x-y=32$ on colour 0, or $x+y=7$ on colour 1. The two line price tables for the given colour in [Board40.lean](../lean/Board40.lean) imply
$$
 313K-23H\le19718,\qquad 290K+23H\le18292 .
$$

Indeed, the four lists give nonnegative integer prices for levels of $x,y,x+y,x-y$, with missing entries read as zero. In the first table their sum over all lines is 9859. Every site is covered to height at least 313 except on the marked line, where height 290 suffices. In the second table the sum is 9146. Every site is covered to height 290 and those on the marked line to height 313. Multiplying the site constraints by the weights and using the capacity two on every line proves the two inequalities. Each check takes just 800 sites per table.

At $K\ge63$ this forces
$$
                 \frac{1}{23}\le H\le\frac{22}{23}.
$$
Even requiring only **this one line total** to be integral excludes mass 63. The [62-point list](40even-four.json) attains the four-direction upper bound. Reflection $x\mapsto39-x$ handles the other colour.

## Checking the fractional value

[Value40.lean](../lean/Value40.lean) supplies a four-direction feasible packing of total mass $678097764/10760274$ and a cover with unit 322 costing $20292/322$. They agree. The [rational data](fractional/40-0.json) and [independent Python code](fractional/check.py) also verify a packing of the same mass with every slope constrained. The inequalities $P\le L$ and reflection finish the comparison.

Run from this directory

~~~sh
python -B -S forty.py
python -B -S check.py
~~~

See the [short verification log](../verification/forty.txt), [coordinate checks](../verification/boards.txt) and [Lean reproduction guide](../lean/README.md). The formal theorems in the namespace **Prellberg.Board40** are **four** (single integer line), **bound** (both colours), **value** and **strict_floor** (four-direction fractional value and comparison for colour 0). [FourTables.lean](../lean/FourTables.lean) proves the exact four-direction integer maximum for colour 0. The all-direction fractional equality here uses the Python certificate.
