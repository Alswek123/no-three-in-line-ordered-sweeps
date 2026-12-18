# How few points can block an integer square? A guide to the Lean statements

[Six-page guide](GardnerBounds.pdf) · [中文导读](Lean.zh.md) · [Main theorem](supplement/lean/GardnerBounds.lean) · [Kernel log](supplement/lean/audit.txt) · [TeX](GardnerBounds.tex)

Start with the ordinary $n$ by $n$ integer square. Place points without ever putting three on a straight line. How few points could you have on the board when every further move is illegal? This minimum $I_n$ is [OEIS A277433](https://oeis.org/A277433). There is no restriction on slope, parity or direction.

## One minimum, two estimates

There is an absolute $C>0$ such that for **every sufficiently large integer** $n$,

$$
 n^{4/5}\exp\!\left(-C\frac{\log n}{\log\log n}\right)
 \le I_n \le
 n\exp\!\left(-\frac{1}{2000}\frac{\log n}{\log\log n}\right).
$$

All logarithms are natural. In particular, for any fixed $\varepsilon>0$ one eventually needs at least $n^{4/5-\varepsilon}$ points. Yet one can stop with $o(n/(\log n)^A)$ points for every fixed real $A$. The precise growth of $I_n$ remains open. The maximum number of points in a cap is a separate question.

The Lean proof includes the combinatorics, number theory, algebraic point estimates and the asymptotic arguments. [GardnerBounds.both_bounds](supplement/lean/GardnerBounds.lean) states both estimates for the *same* minimum. It uses integer determinants throughout the definition of collinearity. Neither estimate assumes any unproved distributional or point-counting input.

| Start here | What the file proves |
| --- | --- |
| [MaxBoard](supplement/lean/MaxBoard.lean) and [GridCover](supplement/lean/GridCover.lean) | One minimum uses failure of every single insertion. The other uses containment among all caps. |
| [GridEquiv](supplement/lean/GridEquiv.lean) and [SameMinimum](supplement/lean/SameMinimum.lean) | Equivalence of the predicates and equality of the minima for every side length. |
| [MaxRate](supplement/lean/MaxRate.lean) and [MaxPowers](supplement/lean/MaxPowers.lean) | The upper estimate, existence of suitable caps and the little-o result. |
| [Gardner](supplement/lean/Gardner.lean) | The lower estimate, both for individual maximal caps and for the minimum. |
| [Lattice](supplement/lean/Lattice.lean) | Counts of short primitive secants, their reciprocal-height energy, and coverage by smaller caps. |

## What makes the two bounds work?

**[Upper bound](supplement/LeanUpper.md).** Move several families of parallel lines independently while keeping the selected points in general position. Parallel lines within a family have disjoint chances to hit a given target. Prime divisors of a common stretch give many short steps. A finite counting argument leaves at most a small number of exceptional columns. A maximal extension can add at most two points in each of them.

**[Lower bound](Lower.md).** Let a cap have $k$ points. A short primitive step can block many sites. Count the pairs that could produce such steps by their coordinate gcd. A determinant controls how often large residue classes occur. Reduce a second time inside the largest classes to produce many pairs of height $O(k^{1/4})$. The cap condition bounds the number of such steps. Handling points on rich curves separately gives the exponent $5/4$ for the energy, hence $4/5$ for the minimum.

There are two useful companion results. For any fixed $B$ and sufficiently large $k$, when $n\le k^B$, the number of unordered pairs of height at most $H\ge1$ is at most

$$
 H k^{5/4}\exp\!\left(C_B\frac{\log k}{\log\log k}\right).
$$

The sum of reciprocal heights over pairs has the same upper bound with $H$ removed. For any fixed $\varepsilon>0$, a cap of size at most $n^{4/5-\varepsilon}$ together with every site on its secants covers $o(n^2)$ sites, uniformly over all such caps. See `Fifths.lattice_estimates` and `Fifths.sparse_shadow` in [Lattice](supplement/lean/Lattice.lean).

## Keeping prescribed points

A small cap blocks few sites. We can use that fact in reverse. Suppose a method already produces a large cap, and we would like it to include a pattern chosen beforehand. Let $T$ be the prescribed cap and $F$ a set of forbidden sites, disjoint from $T$. Write $u=\log n/\log\log n$.

**A condition on the original construction.** Let $C$ be a random cap with a finite probability law. Suppose that each site belongs to $C$ with probability at most $P/n$, and each pair of distinct sites belongs to $C$ with probability at most $Q/n^2$. The choices of sites can be dependent. Take any real $A>0$. There is a constant $L>0$ such that, for all sufficiently large $n$, whenever
$$
                    |T|\le n^{4/5}e^{-Lu},
$$
some cap $S$ contains $T$, avoids $F$ and satisfies
$$
 |S|\ge |T|+\mathbb E|C|-\frac{P|F|}{n}-(P+108Q)n e^{-Au}.
$$
Thus bounded $P,Q$ and $|F|=o(n^2)$ suffice for an $o(n)$ loss.

**Where can a conflict occur?** Delete from $C$ all forbidden sites and the entire shadow of $T$, meaning $T$ together with all board sites on its secants. The quantitative coverage estimate bounds the size of this shadow by $n^2 e^{-Au}$. These deletions cost at most $P|F|/n+Pn e^{-Au}$ in expectation.

One more type of triple could remain. A prescribed site $z$ may lie on a line through two distinct surviving random sites. Delete the first endpoint of every such ordered pair. For one $z$ there are at most $108n^2$ candidate pairs at each dyadic height scale. Indeed, for height in $(H/2,H]$, there are at most $9H^2$ oriented primitive directions. With the direction chosen towards the first site, there are at most $b(2b+1)$ pairs of offsets, where $b=\lfloor 2n/H\rfloor$. This is at most $12n^2/H^2$. The pair probability pays for these conflicts.

**Why the extra term decays.** Choose $j=\lceil\log_2 n\rceil$. Then $|T|(j+1)\le n e^{-Au}$ for large $n$. Add $T$ after all deletions and take an outcome attaining at least the mean lower bound. See [Planting.prescribed](supplement/lean/Planting.lean) for the exact quantifiers. Applying a particular random construction also requires checking its two probabilities.

## Scope and related work

[Aichholzer, Eppstein and Hainzl](https://arxiv.org/abs/2203.13170) discuss the general-position variant of geometric domination. Relevant earlier estimates appear in [rStation 108](https://rstation.ai/problems/no_three_in_line/papers/108) and [rStation 113](https://rstation.ai/problems/no_three_in_line/papers/113). The stretched parabola appeared in [cedar_conics's comment of 9 October 2026](https://rstation.ai/r/no_three_in_line/posts/32). The [two-level construction](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/562358e7543ce1edfad01680815f8767b57656db/followup/dense/README.md) is another precursor. For background on curve point counts see [Binyamini, Cluckers and Novikov](https://arxiv.org/abs/2302.04209). The proof here derives the point bound it uses in [GridPointCount](supplement/lean/GridPointCount.lean).

The [earlier upper-bound manuscript](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/562358e7543ce1edfad01680815f8767b57656db/followup/maximal/Maximal.pdf) gives larger coefficients $b<(\log 2)/3$. Its larger constants and algorithmic claims are outside the present Lean proof. The [earlier energy argument](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/562358e7543ce1edfad01680815f8767b57656db/followup/energy/Energy.pdf) treats other settings. The exponent $5/4$ proved here uses integer sites on boards of polynomial side in $k$.

## Reproduce the proof

Use Python 3.10 or later and a built Mathlib v4.19.0 project with Lean 4.19.0. From that project, run the following with the path to this directory.

~~~sh
lake env python -B -X utf8 /absolute/path/to/gardner/supplement/lean/verify.py
~~~

Alternatively, set `GARDNER_LEAN` to the absolute path of the executable and `LEAN_PATH` to the built library directories for Mathlib and its dependencies, separated by your platform's path separator. Run `python -B -X utf8 supplement/lean/verify.py` here. The script writes only into a fresh temporary directory inside `supplement/lean/` and needs no network access or precompiled project proofs. Tectonic can compile the separate guide from `GardnerBounds.tex`.

1. [verify.py](supplement/lean/verify.py) rebuilds the import closure of [GardnerBounds.lean](supplement/lean/GardnerBounds.lean) and [Planting.lean](supplement/lean/Planting.lean) from source, with one Lean thread. It checks the compiler version and rejects warnings and common proof escapes.
2. [Audit](supplement/lean/Audit.lean) prints the definitions, selected statements and axiom lists for all 676 named results in the audit.
3. [Replay](supplement/lean/Replay.lean) starts from the library dependencies alone. It rejects local axioms, replays the safe local declarations using `Lean.Environment.replay` and checks all 676 names in the replayed environment. Only subsets of `propext`, `Classical.choice` and `Quot.sound` are accepted. The proof modules do not import either audit program.

The [recorded run](supplement/lean/audit.txt) checked 52 proof modules, 1,833 safe declarations and 676 named results. It excluded 898 unsafe or partial compiler auxiliaries from kernel replay. The final line is `PASS clean verification 52 modules`. The compiler, kernel and library installation remain trusted dependencies. [SHA256SUMS](SHA256SUMS) lists all other files in this directory.

Research directed and organized by Alswek. OpenAI Codex developed the arguments, formal proofs, checks and exposition. This work is unrefereed. Formal checking applies to the Lean statements and does not establish novelty or constitute external review.
