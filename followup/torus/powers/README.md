# Least periods at prime-power widths

[Eight-page proof](Powers.pdf) · [中文导读](zh.md) · [Lean replay](lean/audit.txt) · [Finite checks](checks.txt)

Let $\tau_{m,n}$ be the greatest size of a set on $\mathbb Z_m\times\mathbb Z_n$ meeting every projected primitive lattice line at most twice. Fix a prime $p$ and $a\ge 1$. There is an exponent $e=e(p,a)$ such that

$$\tau_{p^a,n}=2p^a\quad\Longleftrightarrow\quad p^e\mid n\qquad(n\ge 1).$$

The positive periods of the sequence in $n$ are precisely the multiples of $p^e$.

| Width | Exponent | Least period |
|---|---|---|
| $2^a$ | $2a-1$ | $2^{2a-1}$ |
| odd prime $p$ | $2$ | $p^2$ |
| odd prime square $p^2$ | $5$ | $p^5$ |
| odd prime power $p^a$, $a\ge3$ | $2a\le e\le 3a-1$ | $p^e$ |

For example, width 9 first permits 18 points at length 243. At length 81 the number of available directions alone would permit a full set. The argument on pages 5 and 6 shows that two sets differing in size by an odd number would both have to admit perfect matchings.

## Comparison

[Skotnica, arXiv:1901.09012v2, Theorems 3–5](https://arxiv.org/pdf/1901.09012v2#page=2) proves periodicity, relates the first full length to a period, and gives the exponent bound $(a-1)p+2$. His [seminar handout, p. 2](https://kam.mff.cuni.cz/~dsemweb/1920/skotnica.handout.pdf#page=2) also gives binary attainment at $2^{2a-1}$. The counting proof supplies the matching binary lower bound. The odd construction improves the cited bound by $(a-1)(p-3)$ when $p\ge5$ and $a\ge2$. The parity argument settles the odd square case. We leave higher odd exponents between the bounds shown here.

## Formal statements

* [TorBasic.lean](lean/TorBasic.lean) and [TorPrimitive.lean](lean/TorPrimitive.lean) define sites, canonical representatives and projected lattice lines, and compare the two collinearity conventions. [PowScore.lean](lean/PowScore.lean) defines the maximum and periods over positive integer lengths. The first coordinate is the variable length.
* [PowGraph.lean](lean/PowGraph.lean) extracts a strictly contracting graph. [PowLower.lean](lean/PowLower.lean) counts the directions required to connect a fixed site to the remaining rows.
* [PowDigits.lean](lean/PowDigits.lean) defines the recursive graph. [PowUpper.lean](lean/PowUpper.lean) gives the doubled graph construction for all primes.
* [PowPeriod.lean](lean/PowPeriod.lean) derives all periods from the threshold and contains `binary_period` and `odd_period` in the namespace `TorusPower`.
* [SqPeriod.lean](lean/SqPeriod.lean) gives `no_four`, `odd_square_all`, `odd_square_periods` and `odd_square_period` for arbitrary odd primes.

## Reproduce

Run the separate finite checks from this directory with Python 3.10 or later and the standard library.

~~~sh
python -B -S test.py
~~~

The script evaluates the closed digit sum, counts points per line in each family, and tests every cyclic subgroup directly on small examples. The 31 cases have 15,646,484 site-direction evaluations. None is a premise of the Lean theorems.

For the full proof use Lean 4.19.0 and Mathlib v4.19.0. With Elan, Lake and Python installed, run

~~~sh
cd lean
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

If the matching library and its dependencies are already built and on `LEAN_PATH`, run `python -B -S verify.py` there. The [script](lean/verify.py) rebuilds 28 proof modules from source in a temporary directory. [Replay.lean](lean/Replay.lean) replays 384 kernel declarations against the library imports and checks 36 named theorem dependencies. It skips 144 unsafe or partial compiler auxiliaries. The targets use only `propext`, `Classical.choice` and `Quot.sound`. See the [log](lean/audit.txt).

## Scope and credit

Research note, 17 December 2026. Alswek directed the project. OpenAI Codex developed the arguments, formalization, tests and exposition. This is a draft without independent human review. No priority claim is made. These results concern finite tori and leave the planar checkerboard Conjecture 2 open.
