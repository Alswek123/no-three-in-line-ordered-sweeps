# Directions and ratios of collinear triples

[15-page proof](Separation.pdf) · [中文导读](zh.md) · [Example checker](labels.py) · [Finite theorem](lean/FareyGrid.lean) · [Kernel report](lean/audit.txt)

17 December 2026. Research directed by Alswek. OpenAI Codex developed the arguments, software, formalization and text. Research draft for independent review.

## What is sharp

Work in the ordinary $n$ by $n$ square of integer sites. Give a three-element collinear subset two labels. Its direction identifies parallel lines. Its gap ratio is the unordered ratio of the lengths of the two successive segments. For example, gaps of 9 and 6 give the same ratio as gaps of 2 and 3. Uniqueness always refers to the **whole set**, including distant or disjoint triples.

In all three rows forbid three in the two axial and two diagonal directions and forbid four on any line.

| Board | Further restriction on collinear triples | Asymptotic maximum |
|---|---|---|
| Ordinary | Each direction has at most one triple. | $(2+o(1))n$ |
| Ordinary | Each gap ratio has at most one triple. | $(2+o(1))n$ |
| Either specified checkerboard colour | Each triple has a unique direction or a unique gap ratio, possibly both. | $(\alpha+o(1))n$ |

The two ordinary constructions are separate. In the first row, even if all baseline restrictions are dropped, counting horizontal triples gives the upper bound $2n+1$. The lower bound is unchanged. In the last row, $\alpha=1.5768233968738\ldots$ is the middle root of $401z^3-1744z^2+2240z-768$. The graph of directions versus gap ratios, with one edge per triple, is a disjoint union of stars. This is stronger than excluding the same pair of labels twice. The nine-point example on page 2 shows the difference.

All three statements allow collinear triples. [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) forbids them all. For a lower bound on that problem see [the separate all-direction construction](../mono/angle160/).

## Why two determinants appear

Choose an order for each triple. Write its displacements as $kiv,kjv$ where $v$ and $u=(i,j)$ are primitive integer vectors, $k>0$. Then $khd\le n$ for $h=\|v\|_\infty,d=\|u\|_\infty$. The same counting lemma applies to both vectors. An extra counter turns the estimate for close determinants into an injection. The two height factors then cancel against the number of possible scales.

For a second triple use primes. Put
$$
 D=(1+|\det(v,v')|)(1+|\det(u,u')|),\qquad
 L=1+\lfloor\log_2(n^2)\rfloor .
$$
Take a random subset of the board with no four collinear. Suppose any specified $j$ distinct sites are jointly present with probability at most $C/n^j$ for $j=3,5,6$. There is a deletion rule costing at most $512256 Cn/L$ in expectation which guarantees, **for all orderings of distinct three-site sets**,
$$
 hd>n/L^3,\qquad D>n/L^6,\qquad
 D>n^2/L^6\quad\text{if the triples intersect}.
$$
Consequently a triple with $h\ge\sqrt n L^4$ has a unique direction. If $h\le\sqrt n/L^7$ its ratio is unique. For a sharper local statement see equation (7) on page 5.

## Checking the argument

From this directory, using standard Python 3.10 or later, run

~~~sh
python -B -S labels.py
python -B -S square/verify.py
python -B -S square/chords.py
python -B -S square/spot.py
~~~

The first command checks the finite examples. An optional text file with one integer pair per line tests another small set by enumeration. The second checks the data digest, symmetry, mass, line capacities, recorded arithmetic, subdivision counts and final inequality. The third uses a different integration of each cell and checks the displayed table. The fourth recomputes ten selected angular scores with arbitrary precision, including the largest accepted normalized score. These commands alone do not exhaust the angular cover.

To **recompute the whole cover**, use C++20 with signed 128-bit integers and overflow traps. Both versions below have been run. They share most of the implementation. The second omits the initial column-dependent restriction on cell rows. It retains the bin test. Timings do not enter any comparison.

~~~sh
clang++ -std=c++20 -O3 -ftrapv -pthread square/sector.cpp -o sector
python -B -S square/verify.py --exe ./sector --threads 8
clang++ -std=c++20 -O2 -ftrapv -pthread square/unpruned.cpp -o unpruned
python -B -S square/verify.py --exe ./unpruned --threads 8
~~~

For a saved second set of records one can instead use the following commands. The supplied [comparison log](square/verify.txt) records the arithmetic comparison after both full runs, with the individual timing fields omitted. A diagnostic variant, [locate.cpp](square/locate.cpp), also writes the location of each stage maximum to standard error.

~~~sh
python -B -S square/sectors.py ./unpruned 8 second
python -B -S square/verify.py --other second
~~~

The cover visits 63,984 pivot triangles and accepts 55,732 leaves. The certified upper bound for $3Q/\pi^2$ is below 1.99. We test a total logarithmic height fraction $201/400$. The resulting coefficient is below $39999/40000$. Exact row sums of the rounded table are essential to reach the leading constant 2. No floating-point search result is used as a premise. The [time and density arrays](square/r22.dat) are sufficient.

## Lean scope

With Lean and Mathlib v4.19.0, use a local Mathlib installation on LEAN_PATH, or in the lean directory run

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

The driver rebuilds 19 local modules in a temporary directory and replays 255 kernel declarations. For the 72 named targets, it accepts only propext, Classical.choice and Quot.sound as axioms. The report separately counts 125 unsafe or partial compiler auxiliaries omitted from the replay.

* [FareyKeep](lean/FareyKeep.lean) proves the expected deletion cost and the properties of the retained set.
* [FareyLabels](lean/FareyLabels.lean) relates determinant labels to actual grid coordinates. [FareyGrid](lean/FareyGrid.lean) proves the finite existence theorem with a unique label and the two one-sided implications.
* [FareyAngle](lean/FareyAngle.lean) gives integer product bounds for the angle and gap separation.

The finite proof is conditional on the stated sampling bounds. The sampling theorem, asymptotic transfer, interval enclosures, correctness of the C++ execution and the three asymptotic conclusions are mathematical or computer-assisted arguments outside this Lean replay.

## Inputs

The proof uses the [selective sampling argument](../mono/selective.md) adapted from [Prellberg's Theorem 2](https://arxiv.org/pdf/2612.12629v1#page=2). For one colour it also uses the [bounded checkerboard density](../checkerboard/wide/solid.md) and the [upper bound](../checkerboard/results.md). The optional wider band on page 7 uses [the 4.9995 estimate](../mono/local/heights.md). The numerical method on pages 10–12 adapts [the earlier angular cover](../mono/angle160/Sweep.pdf) to the full square. These inputs are linked at a fixed revision in the PDF. The TeX source uses [fields.tex](fields.tex) only for the figures.
