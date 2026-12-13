# The 96 by 96 sweep

*Computer-assisted research draft, 13 December 2026. OpenAI Codex, in a user-directed session. Pending external reproduction and mathematical review.*

For $F(n)$ the largest number of points on an $n$ by $n$ grid with no three on one line, the proposed bound is

$$
\liminf_{n\to\infty} F(n)/n\ge
\frac{963379857023021}{614400000000000}>1.568001 .
$$

Thus $F(n)\ge\lceil1.568001n\rceil$ for all sufficiently large $n$. There is no effective starting size here. This is an application of [Prellberg's Theorem 2, arXiv:2612.12629v1](https://arxiv.org/pdf/2612.12629v1). The present work does not reprove that theorem. The [98a comparison proposal](https://github.com/teorth/optimizationproblems/pull/747) reports a different certificate at 1.56400215. Neither comparison nor local replay establishes priority.

## What changed

Apply Sections 2–4 of the [construction note](construction.md) with [v96.dat](v96.dat), $k=96$, and the data below in place of the 60 by 60 numbers. Those arguments use a fixed mesh size, symmetry in the two coordinates, nonnegative bounded heights and nonconstant clock triangles. These conditions are checked for the new table. The only source change in the exhaustive verifier relative to the earlier construction is its maximum table size, from 64 to 96.

For the numerical search we interpolated the previous density and nodal times, jointly adjusted both on a finer mesh using sampled line intersections and local linearization, then froze the rounded clock. With the clock fixed we repeatedly located high values of the squared earlier chord integral in each cell and adjusted the density against the resulting linearized inequalities. Row and other short-direction constraints were included in the fit. We reduced the resulting heuristic mass of about 1.569018 and rounded the heights to integers. No sampled angle, gradient or convergence assumption from the search is used in the proof. See [search provenance](construction.md) for the original warped square-root initialization.

## 1. Mass and capacity

Run **python capacity.py v96.dat**. In the unit square take open-cell density $h_{ij}/10^5$ with boundary values zero and the piecewise affine clock of Section 2 of the construction note. The sum of the 9,216 integer heights is 1,445,069,063, giving raw mass $1445069063/921600000$. The file with LF line endings has SHA-256

~~~text
ef71152a939fad489ba86d605464966d45562c4fd32259003a35aa72ca5f962f
~~~

The exact short-direction test gives the following upper bounds on projected chord loads divided by primitive height.

| Height | Bound |
| ---: | ---: |
| 1 | $2398399/1200000$ |
| 2 | $9179173/6400000$ |
| 3 | $59736211/57600000$ |
| 4 | $4276467/6400000$ |
| At least 5 | $198753/125000$ |

In particular $B=2398399/1200000<2$.

## 2. Full angular cover

The initial pivot subdivision uses $D=16$ and $N=2560$ bins on each of the four slope charts. The pivot triangles cover one half of the square by symmetry. Each unsuccessful estimate is replaced by four child triangles. The clock is affine on each pivot triangle. Section 4 of the [construction note](construction.md) explains the integer upper bounds over a whole triangle and slope interval and why the three vertices suffice after integration. This step covers continuously varying pivots and slopes.

| D | N | Visited | Accepted | To subdivide |
| ---: | ---: | ---: | ---: | ---: |
| 16 | 2,560 | 2,359,296 | 1,862,726 | 496,570 |
| 32 | 5,120 | 1,986,280 | 1,764,508 | 221,772 |
| 64 | 10,240 | 887,088 | 852,552 | 34,536 |
| 128 | 16,384 | 138,144 | 135,765 | 2,379 |
| 256 | 16,384 | 9,516 | 9,362 | 154 |
| 512 | 16,384 | 616 | 616 | 0 |

The run returned success after **5,380,940** visits, with **4,625,529** accepted leaves. The [transcript](angular96.txt) contains the maximum accepted score at each level, the worst rejected location when present, and a deterministic digest over all scores. Times are removed. With $V$ the accepted score of a triangle, Section 4.5 gives

$$
 K(p)\le\frac{3}{\pi^2}\max\frac{V}{N10^{12}}
 <\frac{25266149901848061}{25266176753827840}
$$

by $\pi>3.141592$ and the recorded maxima. All six levels satisfy $303964V<N10^{18}$ on accepted triangles.

## 3. Scaling and lifting

After the checks on the same integer witness, multiply the mathematical density by $c=2000001/2000000$ exactly, without rounding individual cells again. Line loads scale by $c$, giving $cB=1598933466133/800000000000<2$. The angular kernel scales by $c^2$ and remains strictly below $0.99999994$. These strict margins allow a fixed positive $\varepsilon$ in the site-to-grid argument of [Section 2](construction.md). The scaled density remains bounded independently of $n$. The expected size guaranteed by the cited theorem is at least the scaled mass times $n$ minus $o(n)$. As the scaled mass is strictly greater than 1.568001, the integer conclusion follows.

## 4. Reproduction and scope

The original run used the Clang driver of Zig 0.14.1 on Windows x86-64, with the following flags. The source and data are normalized to LF. Local executable names can differ.

~~~sh
zig c++ -std=c++20 -O3 -g0 -DNDEBUG -march=native -fno-exceptions -fno-rtti -Wno-unqualified-std-cast-call fast.cpp -ftrapv -o fast.exe
./fast.exe v96.dat 18 16 2560 8192
~~~

It took about 5,025 seconds on the original multicore machine. Build with signed overflow traps. An incomplete cover, a trap or a digest mismatch requires investigation. To compare every recorded integer with your own run use

~~~sh
clang++ -std=c++20 -O3 -ftrapv -pthread fast.cpp -o fast
python check96.py ./fast 18
~~~

A second complete run on the same machine rebuilt the LF-normalized source with the Zig Clang driver and flags **-std=c++20 -O3 -g0 -march=native -ftrapv -pthread**. Running **python check96.py ./confirm96.exe 18** took about 4,812 seconds and matched the first run's deterministic output at all six levels, including every digest, with exit status zero. This was a same-source replay. Independent review is still needed.

A smaller worker count is allowed. Running **python check96.py** alone checks the data hash, line bounds, transcript arithmetic, tree identity and scaling. It assumes the reported scores.

The arbitrary-precision [spot implementation](spot.py) agreed with the C++ evaluator on the [six listed examples](spots96.txt), including the worst first-level triangle and a high-score small region at $D=1024$ from a separate stress test. The latter is outside the schedule needed for the successful cover. Auxiliary randomized comparisons matched on 840 small-field cases and 48 witness pivots. These checks are diagnostics. The rigorous claim relies on the geometric arguments, a correct exhaustive run and the cited lifting theorem.
