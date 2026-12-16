# A Lean proof of the cyclic zero cases

[Definitions](CyclicProblem.lean) · [Two final theorems](CyclicFinal.lean) · [Kernel replay](replay.txt) · [Research note](../Cyclic.pdf)

*16 December 2026. OpenAI Codex developed the argument and its Lean formalization during a user-directed investigation. The connection between this formal statement and the question is open for independent review.*

## Statements

Fix a positive integer $n$. A function $f$ on $\mathbb Z/n\mathbb Z$ avoids triples if

$$
(j-i)(f(k)-f(i))-(f(j)-f(i))(k-i)\ne0\pmod n
$$

whenever $i,j,k$ are pairwise distinct. The definition uses a determinant over the ring. Other definitions of lines over rings can give different counts.

[**CyclicTriples.classification**](CyclicFinal.lean) proves that an avoiding permutation exists exactly for $1,2,4,6,8,12$. In particular the composite exceptions are $4,6,8,12$. This addresses the positivity part of [Cooper and Hyatt, Question 2](https://arxiv.org/pdf/2501.02331#page=7) under the [A379299](https://oeis.org/A379299) convention.

[**CyclicTriples.graphs**](CyclicFinal.lean) proves the companion result for arbitrary functions. The admissible moduli are the same six together with all primes. Over a prime field the graph of $x^2$ supplies an example. At an odd prime the graph cannot be an avoiding permutation.

The formalization covers both equivalences, including all finite cases. It leaves the quantitative lower bound $n/48$ and the separate exact positive counts to the research note and accompanying programs.

## How the proof is organized

- [CyclicDown](CyclicDown.lean) restricts a graph to an arithmetic progression and descends to a divisor. This can lose injectivity. [CyclicReduction](CyclicReduction.lean) uses the stronger obstruction for arbitrary graphs. [CyclicPositive](CyclicPositive.lean) checks the six witness permutations, including their inverses.
- [CyclicPrime](CyclicPrime.lean) handles odd primes and squares of primes at least five. [CyclicCRT](CyclicCRT.lean) uses incidence and second-moment identities in two affine planes for products of distinct primes at least five.
- [CyclicSmallPrime](CyclicSmallPrime.lean) treats products $pq$ with $p=2,3$ and $q+1>4p$. A heavy line modulo $p$ gives an arc of $q+1$ points in the other plane. [CyclicConic](CyclicConic.lean) and [CyclicQuadratic](CyclicQuadratic.lean) provide the geometry used here.
- [CyclicFinal](CyclicFinal.lean) closes the eight remaining exclusions and supplies the unconditional theorems.

## The eight exclusions

These checks have their own proofs in Lean. Neither the external C++ logs nor Python search results are inputs.

| Moduli | Argument |
| --- | --- |
| 9, 10 | [Normalize](CyclicNineTen.lean) the first two ordinates to zero by subtracting an affine function. Test the next values successively, discarding branches with a zero determinant. |
| 14, 33 | In the larger field each row is a parabola. A common affine change of coordinates puts two rows in the form $x^2$ and $ax^2+c$. A same-colour chord must miss every other row. Each of the two rows needs four abscissae of one colour. [CyclicFourRows](CyclicFourRows.lean) rules this out. |
| 21 | [CyclicSeven](CyclicSeven.lean) uses a third disjoint parabola. Each of the first two rows needs a triple whose three chords miss both other parabolas. |
| 15 | [CyclicPaint](CyclicPaint.lean) and [CyclicTriple](CyclicTriple.lean) reduce the three rows to a finite colouring test. Adding an affine function to the colours normalizes the first colours of two rows. [CyclicFive](CyclicFive.lean) checks the remaining branches, including triples that use all three rows. |
| 16 | [CyclicEightGraph](CyclicEightGraph.lean) gives two restrictions on an avoiding function modulo eight. [CyclicSixteen](CyclicSixteen.lean) applies them to two different slices. The resulting identities would force $0=0+2+4+6$ modulo eight. |
| 24 | A heavy line modulo three would produce more than eight labels with no zero determinant modulo eight, contradicting [CyclicEightBound](CyclicEightBound.lean). See [CyclicTwentyFour](CyclicTwentyFour.lean). |

## Reproduction

Use Lean 4.19.0 and a built Mathlib v4.19.0. With the library path set, run `python -B -S verify.py` in this directory. Alternatively run `lake env python -B -S /absolute/path/to/verify.py` from the Mathlib checkout. No third-party Python package is needed.

The driver builds all 37 modules in a new directory, using one Lean worker at a time. The finite reductions can take several minutes and several gigabytes of memory. [CyclicReview](CyclicReview.lean) replays the safe local declarations against a fresh library environment, rejects local axioms, checks the targets and reports any skipped unsafe or partial compiler auxiliaries. The [recorded check](replay.txt) covers 706 kernel declarations. The two final theorems use only `propext`, `Classical.choice` and `Quot.sound`. The run is a machine check under the usual trust assumptions on the kernel and libraries.
