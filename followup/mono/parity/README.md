# A parity split for the checkerboard problem

[16-page proof](Parity.pdf) · [TeX](Parity.tex) · [中文导读](zh.md) · [Finite proofs](lean/README.md) · [Replay record](lean/audit.txt)

17 December 2026. Research directed by Alswek. OpenAI Codex developed the argument, computations, Lean files and text. Computer-assisted research draft for independent review.

## A fixed family of density 55%

Use either fixed colour of the $n$ by $n$ square. Forbid four on every line. Forbid three on rows, columns and diagonals of slope $\pm1$. Write $b\ge a$ for the absolute components of an unoriented primitive step. Forbid three also in **every** direction with

$$
                    a+b\ \text{odd},\qquad 7/40\le a/b\le1.
$$

The maximum is $(\alpha+o(1))n$ where $\alpha=1.5768233968738\ldots$ is the middle root of $401z^3-1744z^2+2240z-768$. These directions have natural density $(2/3)(1-7/40)=11/20$ by height $b$. Any fixed family with $\sum b^{-2}<\infty$ may be added.

For the [previous 51% family](../peeling/README.md) we used one common density. Here on the chosen colour we distinguish even and odd first coordinates. Following the primitive step $(3,2)$ from a point of that colour, only every second site has the same colour. All these sites share one tag. For $(3,1)$ the two tags alternate. This permits complementary densities on the two tags and two different orders. The paper gives the exact coefficients and two exhaustive geometric enclosures.

This is a proportion of primitive directions. **Collinear triples are allowed.** For [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9), which forbids every such triple, see the separate [all-direction lower bound](../angle160/README.md).

## Separation, including comparisons between the two types

For a triple, let $r,s$ be the two successive gaps in primitive steps. Take $q=a/b$ and $w=\min(r,s)/(r+s)$ in lowest terms. Denote the one with larger denominator by $z$ and the other by $y$. Take $z=q$ in a tie.

Set $L=1+\lfloor\log_2 n\rfloor$. The same construction allows the following separations.

* $|z(T)-y(T)|>1/L^2$ for any remaining triple $T$.
* For different triples $T,U$, the distance of $z(T)$ from **both** $q(U)$ and $w(U)$ is greater than $1/(nL^3)$. When they share a site the distance exceeds $1/L^3$.

[Page 2](Parity.pdf#page=2) shows a ten-point example. For each possible source triple one may also specify lists of short intervals in advance. Theorem 2 gives precise bounds. Its second construction allows $\lfloor n^{1/5}\rfloor$ entries in each list without the fixed 55% requirement. Both versions strengthen the [unique-label conclusion](../../separation/README.md) for one colour.

## Reproduction

From this directory run the following commands with Python 3.10 or later. Use the same relative location of the [prior input files](../../checkerboard/wide/solid.md) as in this repository.

~~~sh
python -B -S words.py
python -B -S verify.py
~~~

The first checks the three extra height ranges, the worked example, the finite deletion constant and all 363,504 decodings for 121,168 oriented nonbasic shapes of span below 180. The second verifies checksums, basic and extra projection caps, both cubic-field input generators, the round counts and both angular thresholds. Both check the allowance for the two end ranges and the extra middle interval on page 11. See [words.txt](words.txt) and [verification.txt](verification.txt).

The short commands alone do not check every projection in the angular cover. To reproduce all geometric tests use a C++20 compiler with signed 128-bit integer support and overflow traps. The programs may take hours.

~~~sh
clang++ -O3 -std=c++20 -pthread -ftrapv halfspaces.cpp -o hs
clang++ -O3 -std=c++20 -pthread -ftrapv strips.cpp -o ts
python -B -S verify.py --threads 8 --halfspaces ./hs --strips ./ts
~~~

| Method | Signed slope bins | Rounds | Total pivot visits | Remaining |
|---|---:|---:|---:|---:|
| [Halfplanes](halfspaces.txt) | 18,480 | 76 | 10,641,849 | 0 |
| [Triangle strips](strips.txt) | 19,800 | 79 | 23,577,121 | 0 |

The two enclosures are alternatives based on the same algebraic input. Each uses integer inequalities and takes a separate valid order. To check just one, use for instance **python -B -S verify.py --only strips --strips ./ts**. The fingerprints are diagnostics. None of the proofs relies on collision resistance.

## Dependence on earlier results

The input [density](../../checkerboard/wide/solid.md) and [upper bound](../../checkerboard/results.md) refer to the four basic directions. The [joint sampling lemma](../local/sampling.md) adapts [Prellberg's Theorem 2](https://arxiv.org/pdf/2612.12629v1#page=2). Row II on page 3 additionally uses the [4.9995 bound](../local/heights.md). The earlier [reverse-order calculation](../peeling/intervals.md) explains the original unsigned enclosure method.

The [Lean proofs](lean/README.md) give finite implications. The connection from the full grid to the encoded catalogue, geometric C++ computation, probabilistic sampling argument and asymptotic conclusions remain outside that replay.
