# The width-six conjecture on the discrete torus

[Four-page proof](Six.pdf) · [中文导读](zh.md) · [Original question](https://arxiv.org/pdf/1901.09012v2#page=4) · [Lean replay](lean/audit.txt)

For positive integers $m,n$, let $\tau_{m,n}$ be the maximum number of sites on $\mathbb Z_m\times\mathbb Z_n$ with no three distinct sites on a common projected primitive lattice line.

**For every integer $k\ge 1$, $\tau_{6,3\cdot2^k}=8$.** This proves the assertion posed by Michael Skotnica on page 4 of [arXiv:1901.09012v2](https://arxiv.org/pdf/1901.09012v2#page=4). At $k=0$ the value is four. The same proof gives eight whenever $6\mid n$ and $9\nmid n$.

In fact, every positive period of $n\mapsto\tau_{6,n}$ is a multiple of 108, and every positive multiple of 108 is a period. The table below follows directly, with no search assumption on the upper bounds. The preprint anticipated this period from the conjecture and earlier data.

| $\gcd(n,108)$ | $\tau_{6,n}$ |
|---|---:|
| 1 | 2 |
| 2, 3, 4 | 4 |
| 9, 27 | 6 |
| 6, 12 | 8 |
| 18 | 10 |
| 36, 54, 108 | 12 |

The proof splits by binary labels and retains multiplicities in a projection to the ternary plane. At least five sites in one binary class on the 18-case board force reduction modulo three to be injective on that class. Every pair of sites agrees in at least one of three binary labels. These facts give the upper bound ten without exhaustive search.

## Formal statements

All names below are in the namespace `TorusSix`.

* [TorPrimitive.lean](lean/TorPrimitive.lean) compares triples on cyclic cosets with projected primitive lines.
* [TorConjecture.lean](lean/TorConjecture.lean) defines the maximum with canonical representatives and primitive lines. The theorem `skotnica` quantifies over every positive $k$.
* [TorTable.lean](lean/TorTable.lean) gives all positive $n$. [TorPeriod.lean](lean/TorPeriod.lean) proves `all_periods` and `least_period` directly for the maximum.
* [TorCertificate.lean](lean/TorCertificate.lean) proves a necessary divisibility for collinearity. [TorWitness.lean](lean/TorWitness.lean) checks the lists by kernel reduction, using that divisibility to exclude every triple.

## Reproduce

Use Python 3.10 or later. The finite test requires only the standard library. It enumerates all steps and checks each cyclic subgroup through every selected site in each of the eight examples.

~~~sh
python -B -S six.py
~~~

See [the recorded output](checks.txt). This direct enumeration is independent of the determinant test used in the Lean proof.

Use Lean 4.19.0 and Mathlib v4.19.0 for the full proof. With Elan, Lake and Python available, start in this directory and run

~~~sh
cd lean
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

If the matching Mathlib and its dependencies are built and already on LEAN_PATH, run the last Python command directly. The [verification program](lean/verify.py) rebuilds the 13 modules in a temporary directory and runs [Replay.lean](lean/Replay.lean). It checks the proofs against library imports, rejects local axioms, checks that the requested targets were replayed, and permits only the standard axioms propext, Classical.choice and Quot.sound for these targets. Unsafe and partial compiler auxiliaries are outside the replay. The stored run checked 169 kernel declarations and 16 specific theorems.

## Scope and credit

Research note, 17 December 2026. Alswek directed the project. OpenAI Codex developed the proofs, formalization, checks and exposition. This is a research draft without independent human review. No priority claim is made. The result concerns finite tori. Prellberg's planar checkerboard Conjecture 2 remains open in this work.

See also M. Skotnica, [No-three-in-line problem on a torus: periodicity](https://doi.org/10.1016/j.disc.2019.111611), Discrete Mathematics 342 (2019), 111611. The exact statement addressed here is in [version 2 of the preprint](https://arxiv.org/pdf/1901.09012v2#page=4).
