# Blocks of exact values for symmetric differences of lines

[Research draft, 14 pages](Blocks.pdf) · [中文导读](zh.md) · [Full block theorem in Lean](../lean/AxisStandard.lean) · [Replay transcript](../lean/blocks_replay.txt)

For an odd prime power $q$, let $f(r)$ be the smallest number of points covered an odd number of times by $r$ distinct lines of $\mathrm{PG}(2,q)$. Balister, Bollobás, Füredi and Thompson ask for information on $r\le 2q^{3/2}$ on [page 15](https://arxiv.org/pdf/1303.4117#page=15). Here we give exact values on consecutive runs of even arguments. The [earlier inverse theorem](../inverse/README.md) is used throughout.

This is an AI-assisted research draft for independent review. No priority or editorial decision is implied.

## Formula

Write $Q(D)=136D^2-30D+1$. Take $d$ even, $q\ge Q(d+2)$ and $k\ge0$ integral. Put $L_k=kd-\lceil 3k^2/2\rceil$ and $W_j=(d+1)q+1-2j$. If $(2k+3)^2<d$ and $L_k\le j<L_{k+1}$, then $f(W_j)=q+1+d-2a$, where

* $a=k+1$ for $j\not\equiv k\pmod2$.
* For $j\equiv k\pmod2$, take $a=k+2$ when $j\ge L_k+2-k+2\sigma_{(q-1)/2}(k)$ and $a=k$ otherwise.

Here $\sigma_m(k)$ is the least number of distinct even residues in $T+T$ over $k$-element sets $T$ modulo $2m$. Doubles count. For example, $f(51q-191)$ equals $q+43$ for $q\equiv3\bmod4$ and $q+47$ for $q\equiv1\bmod4$ when $q\ge366185$.

The geometric reason is a concentration of the changes to a conic on a secant line. The intersections of chords with that line are products of two parameters. Taking discrete exponents turns products into sums. The parity of the sum detects whether the intersection lies on two tangents or none.

## Further results proved in the paper

* Theorem 5 evaluates $\sigma_m(k)$ by a recurrence on divisors. Its four constructions are intervals, lifting through an odd quotient, halving, and the use of two subgroups generating the whole group. The last construction is essential at $m=20,k=9$. Corollary 8 bounds the period in $m$ at fixed $k$.
* Theorem 10 replaces the size condition on $d,k$ by $(k+2)(160+16d/p)\le d$ in characteristic $p$. It adds a capacity test to account for odd sums. Section 7 uses [Lewko's incidence bound, Theorem 1](https://arxiv.org/pdf/2609.27023v3#page=2).
* The number of distinct inputs covered up to $2q^{3/2}$ is at least of order $q\max(q^{1/4},\min(\sqrt q,p))$. In particular this is a positive proportion for primes and squares of odd primes. These are counts of inputs. Many have the same output. The rest of the range and in particular the separate [square-order conjecture (9)](https://arxiv.org/pdf/1303.4117#page=12) remain outside these conclusions.

## Verification

| Scope | Evidence |
| --- | --- |
| Intervals requiring no arithmetic test, Theorem 1 | [BandStandard.lean](../lean/BandStandard.lean) |
| Entire blocks with the existential even-sum test, Theorem 2 | [AxisStandard.lean](../lean/AxisStandard.lean) |
| Long line and constructions | [BandCarrier](../lean/BandCarrier.lean), [BandGrow](../lean/BandGrow.lean), [FlankMinimum](../lean/FlankMinimum.lean) |
| Change of coordinates and the even-sum criterion | [AxisTransport](../lean/AxisTransport.lean), [AxisSums](../lean/AxisSums.lean), [AxisCriterion](../lean/AxisCriterion.lean) |
| Arithmetic recurrence, periodicity, longer blocks, counts of inputs | Paper proofs, outside this Lean verification |
| Finite computations | Reproduction programs below |

The Lean theorems use full lines in Mathlib's projectivization of a three-dimensional vector space and assert least attainable cardinalities. For the environment see the [Lean guide](../lean/README.md). Run in the sibling directory `lean` after installing Lean and Mathlib v4.19.0.

~~~sh
lake env python -B -S verify_blocks.py
~~~

The [verifier](../lean/verify_blocks.py) does a fresh build and replays safe declarations. [single_blocks.py](../lean/single_blocks.py) supplies an alternative single-file export. Interpretation of the statements, the paper arguments and novelty all require independent review.

## Running the calculations

Python 3.10 or later suffices for the arithmetic. Use a prime power, even parameter, block number, position and optionally the characteristic, which defaults to the field order.

~~~sh
python -B -S blocks.py 366199 50 2 96
python -B -S blocks.py
python -B -S divisors.py
python -B -S budget.py
python -B -S incidence.py
~~~

The first command returns the pair $(W_j,f(W_j))$. The second checks the transition at $k=665$ in Section 7. The [witness generator](divisors.py) checks 90,600 constructions in cyclic groups. The [capacity test](budget.py) enumerates the relevant nine-element sets modulo 40 up to translation and checks that at least 28 projections must be selected to lower the cost below nine. The [geometric program](incidence.py) counts lines directly for 686 constructions in the theorem range and compares two counts on 72 additional small examples. These tests alone give no universal lower bounds.

The two C++ programs recompute finite minima by separate methods. Use GCC or Clang with 128-bit integer support. The larger transform needs about 1 GiB of memory. The saved text outputs are included so that the last command can be run separately.

~~~sh
g++ -O3 -std=c++17 sumtest.cpp -o sumtest
g++ -O3 -std=c++17 sumsmall.cpp -o sumsmall
./sumtest > sumtest.txt
./sumsmall > sumsmall.txt
python -B -S table.py
~~~

The [cross-check](table.txt) includes 1,560 distinct minima and 254 entries computed both ways. The [TeX source](articlebody.tex) uses the files in this directory. Run Tectonic on it to obtain the paper with plain page numbers, or use [paper.tex](paper.tex) and [art.py](art.py) for the running heads.
