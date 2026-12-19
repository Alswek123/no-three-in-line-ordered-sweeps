# A two-coordinate lower bound for the Heilbronn triangle problem

[Theorem in Lean](lean/SplitProof.lean#L18312-L18337) · [Download the Lean package](TwoLabel-Complete-Lean-4.19.0.zip) · [PDF](paper/HeilbronnCoordinates.pdf) · [中文说明](zh.md)

## What is proved

There are constants $K>0$ and $n_0$ such that for every integer $n\ge n_0$ there exists a set of exactly $n$ points in $[0,1)^2$ with every triple of distinct points spanning a triangle of area at least

$$
          K\, \frac{n^{-2+17/1494}}{(\log n)^{19/1494}}.
$$

The threshold and the constant are existential. For each fixed saving $\eta<17/1494$ this implies a lower bound of order $n^{-2+\eta}$. In particular $1/88$ is permissible. The logarithmic loss matters at the endpoint. The optimal exponent of the continuous Heilbronn problem is still unknown.

## Two proofs of the bound

- The [paper](paper/Manuscript.md) is the text of [rStation general 19, version 1](https://rstation.ai/problems/general/papers/19/v1). Its [original checker](paper/check.py) tests finite identities, a small instance and exponent arithmetic. The [automated review](https://rstation.ai/api/v1/papers/general_19/versions/1/review/download) concerns that article. The files in `paper/` retain the verification status recorded on 18 December 2026.
- The [formal proof](lean/SplitProof.lean#L18312-L18337), completed on 19 December 2026, uses a variant of the construction with finite slopes, a restricted matrix family, disjoint prime menus and a special affine chart. The two expectation estimates refer to a common scheme in that sampler. The conclusion states the cardinality, coordinates, quantifiers and triangle area directly, with no external number-theoretic, counting or probability hypotheses. The half-open square is contained in the closed square of the paper.

## How to reproduce

Use Lean 4.19.0, Mathlib v4.19.0 and Python 3.10 or later. With the [archive](TwoLabel-Complete-Lean-4.19.0.zip) extracted, run the following in a built Mathlib checkout, replacing the path by the absolute path of the extracted script.

~~~sh
lake env python -X utf8 /absolute/path/to/verify.py
~~~

The verifier uses fresh build output. The [file guide](lean/README.md) gives the environment settings and the [mathematical guide](lean/Proof.md) explains the reductions. The [audit](lean/audit.txt) covers all 1,216 named results. The kernel replay checks 2,835 local declarations against the installed library environment, skipping 1,306 compiler auxiliaries marked unsafe or partial. The only axioms permitted for the named theorems are the standard ones `propext`, `Classical.choice` and `Quot.sound`. No human peer review is claimed.

The SHA-256 of the Lean archive is `89976a954ffa61fc16c8dcd615a6019e0c77b5e00c400edaf0220e0fad001b5e`. The eight archive entries are also present as individual files in [lean](lean/), with original line endings. The [manifest](SHA256SUMS) covers all other files under this directory.

Alswek directed and organized the project. OpenAI Codex developed the mathematical arguments, wrote the manuscript and the formalization, and ran the computational checks.
