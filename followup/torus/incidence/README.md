# Incidences on square and rectangular tori

[Ten-page proof](Incidence.pdf) · [中文导读](zh.md) · [Core audit](lean/audit.txt) · [Combined audit](board/audit.txt) · [Direct checks](checks.txt)

For a finite set of $N$ integer labels, let $B_{u,v}$ count ordered pairs of distinct labels that lie with some third distinct label on the projection of a primitive lattice line to $\mathbb Z_u\times\mathbb Z_v$. We allow their images to coincide. Write $d(n)$ for the number of positive divisors of $n$.

For every positive $n$,

$$N\le n+d(n)\sqrt{N+B_{n,n}}.$$

If every label has the same checkerboard colour, for every positive integer $J$ we have

$$N\le(1+4/J)n+d(n)\sqrt{2^{J-1}(N+B_{2n,2n})}.$$

[Page 5](Incidence.pdf#page=5) treats rectangles of side lengths $p^k n,n$ for any prime $p$, with no coprimality assumption on $n$. The square cap limit is $n+O(\sqrt n\,d(n))$. The limit on a single colour of the square of side $2n$ is $n+O(n/\log n)$.

## Consequences

* **Many pairs.** Fix $\eta>0$. If $N\ge(1+\eta)n$, then for each fixed integer $r\ge1$ and all large $N$ the relevant pair count exceeds $N^{2-1/r}$. The proof works simultaneously for all such $n$. The argument on [page 7](Incidence.pdf#page=7) gives a further lower bound of order $N^2/(\log(2N))^{C_\eta}$.
* **Lattice areas.** Take any $N$ integer points with no three collinear. For each $m\le N/(1+\eta)$, more than $N^{2-1/r}$ ordered pairs admit a third point for which twice the area is divisible by $m$. On one colour the same is true of the ordinary area. This holds for large $N$ without bounds on the coordinates.
* **Checkerboard.** Let $\alpha=1.57682339687\ldots$ be the middle root of $401z^3-1744z^2+2240z-768$. For every positive integer $L$ there is $\delta>0$ such that if $K\ge(\alpha-\delta)n$ points on one colour of an $n$ by $n$ board satisfy the four line capacities, then [page 9](Incidence.pdf#page=9) forces more than $n^{2-1/r}$ bad ordered pairs **of distinct residues** for each fixed $r\ge1$ once $n$ is sufficiently large. For every integer $m$ between $n/L$ and $(\alpha-1/L)n$, take the support modulo $m$ if $m$ is odd, and modulo $2m$ in all cases. Coordinates are reduced before counting, with duplicates removed.

A cyclic triple can come from a genuine triangle in the plane. This restriction on possible constructions leaves [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) open. Conversely, determinant zero modulo a composite number need not imply a cyclic triple. See [page 2](Incidence.pdf#page=2) for a counterexample modulo four.

## Reproduce

The [Python check](check.py) uses the standard library, counts by label, and calculates small cyclic subgroups directly.

~~~sh
python -B -S check.py
~~~

For Lean 4.19.0 and Mathlib v4.19.0 with Elan, Lake and Python installed, run from this directory in the complete repository or in the archive with its directory layout preserved.

~~~sh
cd lean
lake update
lake exe cache get
lake env python -B -S verify.py
lake env python -B -S ../board/verify.py
~~~

The core script needs only the contents of [lean](lean). The [combined script](board/verify.py) uses those sources and 76 earlier modules in [checkerboard/lean](../../checkerboard/lean) as well as the five new board modules. Its optional first argument can specify the earlier source directory. With the library and dependencies already built and available on `LEAN_PATH`, one may omit `lake env`. Both scripts rebuild from source in new temporary directories.

| Audit | Proof modules | Kernel declarations | Named targets | Unsafe or partial compiler auxiliaries skipped |
|---|---:|---:|---:|---:|
| Core | 27 | 401 | 23 | 181 |
| Combined, including the core | 108 | 2352 | 37 | 2937 |

The scripts rebuild the listed proofs against library imports. The named theorems depend only on a subset of `propext`, `Classical.choice` and `Quot.sound`. See [CSqRect](lean/CSqRect.lean), [CSqAsymp](lean/CSqAsymp.lean), [CGridResult](board/CGridResult.lean) and [CGridArea](board/CGridArea.lean). The earlier board input is [the modulus theorem](../../mono/modulus/README.md). Formula (7), the asymptotic choices of $J$ and the logarithmic refinement are mathematical deductions outside Lean.

Research draft, 17 December 2026. Alswek directed the project. OpenAI Codex developed the proofs, formalization, tests and exposition. No independent human review, publication priority or endorsement is claimed.
