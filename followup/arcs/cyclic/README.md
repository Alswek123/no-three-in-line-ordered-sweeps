# When must a permutation contain a collinear triple?

[Eight-page draft](Cyclic.pdf) · [Lean proof of the zero cases](lean) · [中文说明](zh.md) · [Question 2, p. 7](https://arxiv.org/pdf/2501.02331#page=7) · [OEIS A379299](https://oeis.org/A379299)

**Research draft, 16 December 2026.** OpenAI Codex developed this argument and its checks in a user-directed investigation. The proposed proof is open for independent review. No claim of priority or endorsement is made. This note is separate from the papers on odd secants and fractional covers.

## Statement

Use the determinant convention in A379299. An unordered triple of distinct inputs of a function on the integers modulo $n$ is counted when

$$
(y-x)(f(z)-f(x))-(z-x)(f(y)-f(x))=0\pmod n.
$$

Let $\Psi(n)$ be the minimum count over permutations. This draft proposes an answer to the **positivity** part of Cooper and Hyatt's Question 2.

* $\Psi(n)=0$ exactly for $1,2,4,6,8,12$.
* For a composite $n$ outside these exceptions **every function** has at least $n/48$ such triples.
* Separate exhaustive permutation searches give $\Psi(18)=\Psi(21)=16$ and $\Psi(20)=12$. The [earlier table](https://arxiv.org/pdf/math/0408396#page=5) includes the upper bound of 16 at 18. We do not have a formula for the minimum at all composite moduli.

Definitions of collinearity over composite rings can differ. See the examples on page 1. The linear estimate concerns full graphs at composite moduli. A parabola over an odd prime field shows why a statement about all functions needs that qualifier.

## Why the proof works

Passing to each input class modulo $n/d$ transfers the result at $d$ to every multiple of $d$. The restricted functions can have repeated outputs. At $n=pq$, pairs coinciding modulo $p$ have to occupy lines of weight two modulo $q$ unless they contribute bad triples. The same applies with the primes interchanged. Adding the two inequalities cancels the inhomogeneous terms and rules out zero for $5\le p<q$. This alone leaves a weak estimate for close primes. The missing-cell argument in Section 4 controls how many lines could be sparse in either plane. For small first primes we use arcs intersecting in at least five points. Section 5 checks the remaining finite cases.

## Verification

The [Lean proof of the classification](lean/CyclicFinal.lean) checks all eight exclusions and all six positive examples. It also characterizes arbitrary avoiding functions. The [replay](lean/replay.txt) concerns the zero cases only. The quantitative bound and the other exact values are separate. Replay the supplied programs with Python 3.10+ and a GNU or Clang C++17 compiler. Keep Python assertions enabled.

```sh
python3 -B -S descent.py
python3 -B -S witnesses.py
c++ -std=c++17 -O3 direct.cpp -o direct
./direct
c++ -std=c++17 -O3 exact.cpp -o exact
./exact 18 15
./exact 20 11
./exact 21 15
python3 -B -S prefixcheck.py
```

| Files | Use |
| --- | --- |
| [direct.cpp](direct.cpp) · [log](direct.txt) | Unrestricted graphs for the eight moduli. The columns are modulus, existence flag, call count, then counts by depth starting at zero. |
| [descent.py](descent.py) · [log](descent.txt) | Additional check with different order and normalizations. Uses a separate two-row obstruction at 33. Also verifies all six zero examples. |
| [witnesses.py](witnesses.py) · [log](witnesses.txt) | Direct evaluation of example permutations. The entries above 21 are upper bounds here. |
| [exact.cpp](exact.cpp) · [18](eighteen.txt) · [20](twenty.txt) · [21](twentyone.txt) | Exclude permutations up to a specified budget. The counts after each label start at depth two. Both bounds and the symmetry reductions are justified in Section 6. |
| [prefixcheck.py](prefixcheck.py) · [two partitions](prefixes21.txt) | For 21, check the coverage and merge all stored depth histograms. |

The long runs use integer arithmetic. For comparison with the reported logs, run without the optional arguments. To distribute a search, the third argument restricts the normalized second value to one proper positive divisor of the modulus. The fourth and fifth optionally specify the third and fourth values. Include all admissible alternatives and count a shared prefix once after merging.

At 21 the first run fixes the third value when the second is 1. The second run additionally fixes the fourth value whenever the third lies in 2 through 6. The 21 and 106 jobs use the same search algorithm. Both give 12,310,700,152 calls after merging, with equal counts at every depth. The posted [aggregate](twentyone.txt) comes from those two partitions. Each row of [prefixes21.txt](prefixes21.txt) gives the run number, the second through fourth values (−1 means unrestricted), and the counts starting at depth two. The final Python command above checks the recorded data. Adding `--executable ./exact --job 108` reruns that one job. Omit `--job 108` while keeping the executable to repeat all 127 jobs. A full replay can take hours.

To typeset, compile `articlebody.tex` directly, or compile `paper.tex` with Tectonic and run `python3 art.py paper.pdf Cyclic.pdf` with reportlab and pypdf installed for the running heads. The mathematics is in the included TeX sources.
