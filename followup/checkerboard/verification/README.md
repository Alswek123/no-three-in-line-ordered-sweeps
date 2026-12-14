# Local verification record, 14 December 2026

These are captured outputs from one machine. They document reproduction and do not substitute for checking the statements, reviewing the proof or running the programs again.

| Output | Command or method |
| --- | --- |
| [lean-120.txt](lean-120.txt) | From the lean directory run **python -B verify.py** with Lean and Mathlib on the search path. |
| [lean-133.txt](lean-133.txt) | Same procedure with **--wide**, using the second table. |
| [short-check.txt](short-check.txt) | Run **python -B -S short_check.py** in the wide directory for a second check of the [signed price argument](../wide/signed.md). |
| [periodic.txt](periodic.txt) | Run **python -B -S periodic.py** in the wide directory for an exact check of the [periodic inequalities](../wide/periodic.md). |
| [periodic-count.txt](periodic-count.txt) | Run **python -B -S periodic_count.py** in the wide directory for the finite counts and examples. |
| [gaps.txt](gaps.txt) | Run **python -B -S gaps.py** in the wide directory for [the 1,933 bound](../wide/gaps.md). |
| [parity-cut.txt](parity-cut.txt) | Run **python -B -S parity_cut.py** there for [the second residue](../wide/parity-cut.md). |
| [searches.txt](searches.txt) | [Transcript, control, tuple comparison and partial replay procedure](../boards/solver/README.md). |
| [forty.txt](forty.txt) | Run **python -B -S forty.py** in boards for [one integer line](../boards/forty.md). |
| [fractional.txt](fractional.txt) | Run **python -B -S check.py** under [boards/fractional](../boards/fractional/README.md). |
| [boards.txt](boards.txt) | Run **python -B -S check.py** in the boards directory for the [explicit subsets](../boards/README.md). |
| [integer-gap.txt](integer-gap.txt) | Run **python -B -S integer_gap.py** in the wide directory. This checks the two perturbed covers, algebraic constants and finite enumeration in [the integer gap proof](../wide/integer-gap.md). |
| [certificates.txt](certificates.txt) | From the checkerboard directory run **python -B -S** followed by each displayed command. The slope columns are the normal, leaf count and density bound in units of $10^{-13}$. |
| [sweep.txt](sweep.txt) | Run **python -B -S wide/sweep.py**. The columns are the normal, span count and an upper bound on the fraction of capacity in billionths. |
| [solid.txt](solid.txt) | Run **python -B -S wide/solid.py** for the bounded density. The four columns are the two normal coordinates, span count and upper fraction of capacity in billionths. |
| [quadrature.txt](quadrature.txt) | Run **python -B -S wide/quadrature.py** for the sharper upper bounds. |
| [completion.txt](completion.txt) | Run **python -B -S wide/completion.py** for small regression tests of the matching reduction. |
| [crosscheck.txt](crosscheck.txt) | Run **python -B -S wide/crosscheck.py** for alternative checks of the mixture and the sampling error. |

Both Lean runs built 87 modules from source in separate empty temporary directories with an existing compiled Mathlib cache. Each also used [Lean kernel replay](../lean/KernelReview.lean) on local proof terms in a library environment. Check the last lines for [Prellberg.conjecture_one and Prellberg.uniform_bound](../lean/Prellberg.lean) and the axiom lists. The third replayed theorem is [Prellberg.refined_upper](../lean/FiniteRate.lean). The next five are the [diagonal conic construction](../lean/Conic.lean) and [integer bounds](../lean/Integral.lean). The next eight cover [side 22](../lean/Board22.lean), [side 23](../lean/Board23.lean), [denominators](../lean/Denominator.lean), [integer masses](../lean/BillBound.lean) and the [strict gap and exception](../lean/IntegerGap.lean). The last 17 include [side 40](../boards/forty.md), [further constructions](../lean/MoreBoards.lean), [four-direction maxima](../lean/FourTables.lean), [the periodic cut](../lean/CircularCut.lean) and [the bounded-gap theorem](../lean/Syndetic.lean). The two replays checked 2,048 and 2,061 kernel declarations respectively, including axiom checks on 33 named results in each run. See the [setup and scope](../lean/README.md). In a temporary negative control, increasing the first integer coefficient of the first encoded mass by one caused the kernel check of the total mass identity to fail as expected.

The interval method was also repeated with scale $10^{17}$, root bracket scale $10^{80}$ and 96 angular cells. The normalized triangle bound was $985747793351398167/10^{17}<11$ and the stronger finite test again used 4,463 leaves. This is a precision sensitivity test of the same code. The polynomial sweep uses a different maximization method and includes two negative controls for the older table. The relation between the formal statement and the intended LP, the all-slope checks and the hypergraph arguments require external mathematical review.
