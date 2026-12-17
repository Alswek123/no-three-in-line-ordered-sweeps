# Guaranteed divisors of lattice triangle areas

[Proof, 12 pages](Areas.pdf) · [LaTeX source](Areas.tex) · [中文导读](zh.md) · [Lean theorem](lean/AreaExact.lean) · [Common factors](lean/AreaNormalized.lean) · [Replay log](lean/audit.txt)

## Classification

Given $1\le m<N$, take any $N$ points of $\mathbb Z^2$ with no three on a line. Must some triangle have **doubled area** a positive multiple of $m$? The answer is yes exactly when $N>b(m)$.

| $m$ | $b(m)$ |
| --- | --- |
| $2,4,6,10$ | $m+2$ |
| $1$ or any odd prime | $m+1$ |
| All remaining positive integers | $m$ |

For $N\ge13$, every positive $m\le N-2$ is guaranteed. The triangle may depend on $m$. The last candidate $N-1$ is guaranteed exactly when composite. Twelve points can miss $10$.

If $d>0$ divides all doubled areas, the same classification holds for the quotients, universally over sets with that restriction. The counterexamples even have constant $y-x$ modulo $d$. On one checkerboard colour take $d=2$, so the theorem concerns **ordinary area**.

## Reading the proof

- Pages 2–4 reduce the upper bound to a few families of moduli. Repetitions in one prime plane force isolated two-point lines in a second plane. Two second-moment inequalities cancel at size $pq$.
- Pages 5–6 use two conics through one frame for $2q$. The exceptional calculation at $q=7$ fits on a single page.
- Pages 7–8 handle $12,20,4,8$ and finish the descent. At modulus eight the note uses a parity proof of the local rule, and Lean checks the rule by finite reduction.
- Pages 9–10 give matching examples whenever $m<N\le b(m)$ and explain simultaneous division by a common factor.
- Page 11 gives a **separate, non-formal** estimate $\mu(p^2)\le p^2-p+2$ for primes $p\ge5$. Here $\mu$ is the maximum size avoiding zero determinants modulo the indicated modulus. This improvement is unnecessary for the classification.

The classification is restricted to $m<N$. In particular it does not assert attainment of $b(m)=m$ for arbitrary composite moduli. The determinant can vanish modulo a nonsquarefree modulus on a triple that is not on a cyclic line. The example at modulus four on page 3 illustrates the distinction. The theorem supplies a necessary condition in the [planar checkerboard problem](https://arxiv.org/pdf/2605.09215v2#page=9), which also has a board-size restriction.

## Reproduction

For the tables, examples and sampled identities, run the following from this folder with Python 3.10 or later. It uses the standard library and no Lean files.

```text
python -B -S check.py
```

See [checks.txt](checks.txt). The tests include all triples of the four small examples, their scaled copies, the conic examples for odd primes through 101, the order-seven tables, the local parity rule at eight and two summation identities from page 11. Sampled tests do not establish any universal claim.

From a fresh copy with Git, Python and [elan](https://github.com/leanprover/elan), use the pinned Lean 4.19.0 and Mathlib v4.19.0 environment.

```text
cd lean
lake update
lake exe cache get
lake env python -B -S verify.py
```

The first two Lake commands obtain dependencies. In an environment with that toolchain and Mathlib already on the Lean search path, run `python -B -S verify.py` under `lean/`. The script compiles 42 local modules in a fresh temporary directory. [Replay.lean](lean/Replay.lean) rejects local axioms, replays 718 kernel declarations and checks 35 named theorems against the axiom allowlist `propext`, `Classical.choice`, `Quot.sound`. It skips 212 unsafe or partial compiler auxiliaries. This checks the formal statements relative to the Lean kernel and the imported libraries. The informal note, its translation, the Python checks and any claim about the literature are outside that check.

| File | Main names in `LatticeAreas` |
| --- | --- |
| [AreaBase](lean/AreaBase.lean) | `Avoid`, `Limit`, `large_pair` |
| [AreaThreshold](lean/AreaThreshold.lean) | `general`, `area`, `every_modulus` |
| [AreaExamples](lean/AreaExamples.lean), [AreaConic](lean/AreaConic.lean) | `exceptional`, `twelve_points`, `odd_sharp` |
| [AreaExact](lean/AreaExact.lean) | `boundary`, `classification`, `edge_iff` |
| [AreaScale](lean/AreaScale.lean), [AreaNormalized](lean/AreaNormalized.lean) | `normalize`, `common_iff`, `scaled_iff`, `checkerboard_iff`, `every_area` |

To regenerate the note use `tectonic Areas.tex` from the note directory. The [manifest](SHA256SUMS) covers the distributed files except the manifest itself.

## Context and provenance

Kurz's [Tables 1 and 3](https://arxiv.org/pdf/1401.4333#page=9) already give torus maxima at several of the small moduli. [Stępień](https://doi.org/10.1007/s00026-020-00503-6) studies ovals of size $2p+2$ for odd primes $p$. The proof above also excludes $2p+1$ for $p\ge7$. For Segre's theorem see [Ball and Lavrauw, Theorem 46](https://arxiv.org/pdf/1908.10772#page=21). A proof of the conic equation is included. Fourteen `Cyclic*` modules are copied unchanged from the [earlier work in this repository](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/tree/906fe404bbd29d1da8d71cea795e1a2456f34959/followup/arcs/cyclic/lean). For a stronger asymptotic prime-square bound see this [rStation manuscript](https://rstation.ai/problems/no_three_in_line/papers/89).

Research directed by Alswek. OpenAI Codex developed the proofs, formalization, computations and exposition. Research material for review, with no claim of priority, independent human checking or journal acceptance.
