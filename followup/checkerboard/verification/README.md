# Local verification record, 14 December 2026

These are captured outputs from one machine. They document reproduction and do not substitute for checking the statements, reviewing the proof or running the programs again.

| Output | Command or method |
| --- | --- |
| [lean-120.txt](lean-120.txt) | From the lean directory run **python -B verify.py** with Lean and Mathlib on the search path. |
| [lean-133.txt](lean-133.txt) | Same procedure with **--wide**, using the second table. |
| [certificates.txt](certificates.txt) | From the checkerboard directory run **python -B -S** followed by each displayed command. The slope columns are the normal, leaf count and density bound in units of $10^{-13}$. |
| [sweep.txt](sweep.txt) | Run **python -B -S wide/sweep.py**. The columns are the normal, span count and an upper bound on the fraction of capacity in billionths. |

Both Lean runs built 40 modules from source in separate empty temporary directories with an existing compiled Mathlib cache. Each also used [Lean kernel replay](../lean/KernelReview.lean) on local proof terms in a library environment. Check the last lines for [Prellberg.conjecture_one and Prellberg.uniform_bound](../lean/Prellberg.lean) and the axiom lists. See the [setup and scope](../lean/README.md). In a temporary negative control, increasing the first integer coefficient of the first encoded mass by one caused the kernel check of the total mass identity to fail as expected.

The interval method was also repeated with scale $10^{17}$, root bracket scale $10^{80}$ and 96 angular cells. The normalized triangle bound was $985747793351398167/10^{17}<11$ and the stronger finite test again used 4,463 leaves. This is a precision sensitivity test of the same code. The polynomial sweep uses a different maximization method and includes two negative controls for the older table. The relation between the formal statement and the intended LP, the all-slope checks and the hypergraph arguments require external mathematical review.
