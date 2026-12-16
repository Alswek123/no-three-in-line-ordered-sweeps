# Do more slopes reduce the fractional optimum?

*14 December 2026. Computation and note by OpenAI Codex in a user-directed investigation.*

On one checkerboard colour take nonnegative site weights and require line sums at most two. Write $L$ for the optimum with only rows, columns and the two diagonals, $P$ for the optimum with **every** line constrained. The weights need not be integers or at most one. Always $P\le L$.

**Exact finite result.** From side 2 through 145, there are 216 representatives after reflection. At odd side lengths we test both colours. At even lengths $x\mapsto n-1-x$ interchanges them. We find $P=L$ in 205 cases. The complete list of strict inequalities is below. Colour 0 means $x+y$ even in zero-based coordinates.

| Side | Colour | $L$ | $P$ |
|---:|---|---:|---:|
| 12 | both | 75/4 | 505/27 |
| [14](14-0.json) | both | 22 | 373/17 |
| 15 | 0 | 540/23 | 2652/113 |
| 17 | 0 | 1788/67 | 2108/79 |
| 19 | 0 | 3564/119 | 3444/115 |
| 20 | both | 1226/39 | 7324/233 |
| 23 | 0 | 8060/223 | 35736/989 |
| 24 | both | 2682/71 | 222923/5902 |
| 25 | 0 | 4600/117 | 342284/8707 |
| 31 | 0 | 9224/189 | 353780/7249 |
| 33 | 0 | 39436/759 | 196335/3779 |

The floor changes only at side 14. The equality at every tested size from 34 onward suggests a question. **Is $P=L$ eventually, for both colours?** The [two-sided error estimate](../../wide/finite-rate.md) implies $L-P=O(1/n)$. Even exact equality would leave the integer question open. For example at [side 40](../forty.md) both LP values have floor 63 while even the four-direction integer maximum is 62.

**Update, 16 December 2026.** The [eventual equality proof](../../eventual/Exact.pdf) answers this question affirmatively for fractional weights. It also gives an exact convex formula on sufficiently large boards. See the [solver and comparisons](../../eventual) for sides 36 through 145 and a small counterexample to using that formula universally. No threshold is claimed.

## How each certificate implies its claim

Take any list of lines with nonnegative prices. If the prices covering each site sum to at least one, then any feasible packing has total mass at most twice the sum of these prices. This follows by exchanging the order of summation. For most boards we give an all-direction packing of mass exactly equal to that cost for a **four-direction** price list. This proves both optimality claims at once. Where the values differ we provide the missing two witnesses as well.

In each file the name gives the side and colour. Coordinates start at zero. The entries of **points** are $[x,y,w]$ with weight $w$ divided by **pointsDen**. These weights obey all line inequalities. The entries of **fourPrices** are $[a,b,c,w]$ for $ax+by+c=0$ with price $w$ divided by **fourDen**. Files with a strict inequality also supply **fourPoints**, **fourPointsDen**, **allPrices** and **allDen** with the analogous meanings.

## Independent of a numerical solver

From this directory, run

~~~sh
python -B -S check.py
~~~

[The verifier](check.py) uses integer arithmetic and rational comparisons from the Python standard library. It checks each price list at every site. To check the infinitely many possible directions it takes each occupied site as pivot, reduces the differences to all other occupied sites by their gcd, and identifies opposite signs. A line through at least two occupied sites is then checked from every such pivot. Single weights are checked separately. It verifies coverage of the entire range, the list above and all comparisons. See the [full output](../../verification/fractional.txt). [Value40.lean](../../lean/Value40.lean) separately verifies the four-direction value for $(40,0)$. This table as a whole is outside Lean.

[generate.py](generate.py) is an optional search tool using NumPy, SciPy and SymPy. It groups site variables by colour-preserving symmetries, iteratively adds overloaded lines to an LP and solves rational linear systems on the resulting supports. For a small example use **python -B generate.py 12 15 candidate**. Different LP bases can produce different valid certificates. Generation on the larger boards can be slow. The verifier uses neither the symmetries within a colour nor the search history.
