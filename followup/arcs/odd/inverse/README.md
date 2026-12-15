# Divisibility and odd secants in finite projective planes

[Paper](Inverse.pdf) · [中文导读](zh.md) · [Lean statement](../lean/DivStandard.lean) · [Kernel replay](../lean/divisor_replay.txt) · [Direct incidence checks](witness.txt)

**Research draft for review.** OpenAI Codex carried out the investigation, implementation and writing in a user-directed session. No independent review, priority or endorsement is claimed.

For an odd prime power $q$, let $f(r)$ be the minimum size of the symmetric difference of $r$ distinct lines in $\mathrm{PG}(2,q)$. Balister, Bollobás, Füredi and Thompson ask for information on the range up to $2q^{3/2}$ on [page 15](https://arxiv.org/pdf/1303.4117#page=15). The following results concern that request. They leave open many inputs, including the proposed equality in [equation (9)](https://arxiv.org/pdf/1303.4117#page=12) in general.

## Main results

Write $Q(D)=136D^2-30D+1$. All numerical thresholds below are sufficient.

* For odd $h\ge3$ and $q\ge Q(2h+2)$, the minimum at $(2h+1)q-h^2$ is $q+1$ if and only if $h$ divides $q$. Otherwise it is at least $q+5$. The proof forces a set of $h$ parameters to be invariant under $h$ reflections. Its translation group must have order $h$.
* At $7q-9$ lines and $q\ge8465$, the answer is $q+1$ in characteristic three and $q+5$ in all other odd characteristics.
* For even $d\ge2$, $0\le b\le d$ and $q\ge Q(d)$, the minimum at $(d+1)(q+1-d)-2b$ lines is $q+1-d+2b$. There are $\Theta(q)$ arguments of this form. For $q\ge Q(d+2)$, the minimum at $(d+1)q+1-2j$ lines is $q+1+d-2j$ for $j=0,1,2$.
* At $q+2$ lines, the first three distinct sizes of the symmetric difference are $2q-2$, $2q+2$ and $4q-12$ for $q\ge1135$. See the [all-order result on the minimum](../README.md).

## Proof map

| Result | Source |
| --- | --- |
| Divisibility criterion and gap | [DivStandard](../lean/DivStandard.lean) |
| Translation subgroup, existence and construction | [DivPeriods](../lean/DivPeriods.lean), [DivGroup](../lean/DivGroup.lean), [DivBuild](../lean/DivBuild.lean) |
| Geometry forcing the reflections | [DivForce](../lean/DivForce.lean), [DivNormalize](../lean/DivNormalize.lean), [SplitSlope](../lean/SplitSlope.lean) |
| Both values at $7q-9$ | [SplitStandard](../lean/SplitStandard.lean), [SplitMixed](../lean/SplitMixed.lean) |
| Two further families of minima | [StepStandard](../lean/StepStandard.lean), [StepEdgeStandard](../lean/StepEdgeStandard.lean) |
| Equality and the next weights | [StepOptimal](../lean/StepOptimal.lean), [StepLayers](../lean/StepLayers.lean), [StepThree](../lean/StepThree.lean) |
| Restrictions on inverse images | [StepQuadratic](../lean/StepQuadratic.lean), [StepExtremal](../lean/StepExtremal.lean), [StepEdge](../lean/StepEdge.lean) |
| Conic stability and interpolation | [StepStability](../lean/StepStability.lean), [StepPair](../lean/StepPair.lean), [StepProximity](../lean/StepProximity.lean) |

The line minima are least-element statements for families of full lines in Mathlib projective space. The kernel check is distinct from reviewing these statements against the mathematical problem. The interpolation proof extends the [earlier argument](../larger/README.md).

## Reproduction

With Lean 4.19.0 and Mathlib v4.19.0, follow the environment setup in the [Lean guide](../lean/README.md), then run the following command in the sibling directory `lean`.

~~~sh
lake env python -B -S verify_divisor.py
~~~

[The script](../lean/verify_divisor.py) compiles 159 local modules from source in a fresh directory and invokes [the separate kernel audit](../lean/KernelDivisor.lean). The audit reloads the library dependencies, sends the proof terms through Lean's kernel replay, counts skipped compiler implementation details and checks the axiom dependencies of 239 named targets. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. A [single-module exporter](../lean/single_divisor.py) is also supplied.

Run the instance checks from the paper directory.

~~~sh
c++ -std=c++17 -O3 -Wall -Wextra witness.cpp -o witness
./witness
~~~

[The test](witness.cpp) builds small point sets, sweeps every line for its parity, then reverses the count by applying the resulting lines to every point. It compares the entire recovered set. It checks the two branches at orders 8467 and $3^9$, and the divisor examples $h=5,9$ at orders $5^7,3^{10}$. In each extension the code verifies that multiplication by the polynomial variable cycles through all nonzero residues. The largest runs visit billions of incidences and can take several minutes. These are witness checks only. The lower bounds use no numerical search.

To typeset the manuscript, run LaTeX with cross-references on `articlebody.tex`. For the running heads in the supplied PDF, compile `paper.tex` and use `python art.py paper.pdf Inverse.pdf` with ReportLab and pypdf.
