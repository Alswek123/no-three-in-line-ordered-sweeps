# Odd secants of q + 2 points in a finite projective plane

[Lean theorem in Mathlib terminology](lean/OddStandard.lean) · [Kernel replay](lean/replay.txt) · [Seven-page paper](Odd-secants.pdf) · [中文导读](zh.md) · [Original conjecture, page 6](https://arxiv.org/pdf/1303.4117#page=6)

The [paper on sharp deviations](deviations/Deviations.pdf) computes the sharp maximum in the central range and the limiting distribution on scale $q^{1/3}$. It uses the two companion papers below. [Programs and scope](deviations/README.md) · [中文导读](deviations/zh.md).

The [paper on prescribed pairs](joint/Joint.pdf) constructs point sets of prescribed size and odd-line count throughout an interior range. It also gives the fourth-power correction to the number of small minima. [Checks](joint/README.md) · [中文导读](joint/zh.md).

The [last large jump](transition/Transition.pdf) occurs at $2q^{3/2}+\sqrt2\,q^{5/4}+O(q)$ for even inputs up to $q^2/4$, using the threshold $q/2$ on the output. The paper also gives a decision rule in prime order for all but $O(q^{3/2})$ of the $q^2+q+2$ inputs. These are paper proofs. [Programs and proof guide](transition/README.md) · [中文导读](transition/zh.md).

The [paper on consecutive blocks](bands/Blocks.pdf) determines entire intervals of even arguments near odd multiples of $q$. [Theorem 2 in Lean](lean/AxisStandard.lean) gives the transition test by even sums. The divisor recurrence and the positive proportion of inputs for prime and prime square orders use separate paper proofs. [Formulas and programs](bands/README.md) · [Kernel replay](lean/blocks_replay.txt) · [中文导读](bands/zh.md).

The [paper on divisibility and conic stability](inverse/README.md) includes the [next two weights at size $q+2$](lean/StepThree.lean) for large $q$ and a [divisibility criterion](lean/DivStandard.lean) for larger even arguments. [Full replay](lean/divisor_replay.txt) · [中文导读](inverse/zh.md).

**Research draft, 15 December 2026.** OpenAI Codex developed the argument and checks in a user-directed investigation. The minimum, the [classification of all minimizers](lean/equality.md) and the collinear-triple corollary have Lean proofs. Independent review remains open. No acceptance or priority is claimed.

For every odd prime power $q$, write $o(S)$ for the number of lines meeting a set $S$ in an odd number of points, including lines meeting it once. The result is

$$
\min_{S\subset\mathrm{PG}(2,q),\ |S|=q+2}o(S)=2q-2.
$$

Duality gives exactly [Conjecture 11 of Balister, Bollobás, Füredi and Thompson](https://arxiv.org/pdf/1303.4117#page=6) on the minimum symmetric difference of $q+2$ lines. [Ball and Csajbók](https://arxiv.org/pdf/1711.10876#page=1) obtained $2q-c$ for an absolute constant. The paper also gives a minimum of $(q-1)/2$ unordered collinear triples. This problem came out of trying to allow collisions in modular no-three-in-line constructions. It is separate from the unsolved integer checkerboard question in this repository.

**One more line.** The [new draft](plus/Plus-three.pdf) addresses $q+3$ in all odd orders. The answer is $3q-7$ except at seven and nine. The minimum for triples is always $q-1$. The extension to smaller orders uses additional arguments outside Lean. [Details and code](plus/README.md) · [中文导读](plus/zh.md).

**Further results.** The [companion paper](larger/README.md) treats $q+1+a$ points in a growing range. It answers [the separate question on page 15](https://arxiv.org/pdf/1303.4117#page=15) for $q+3$ lines when $q\ge261$. The [Lean proof for collinear triples](lean/TripleLeast.lean) includes the exact projective and affine minima for $q+2$ points in every odd order.

## Where to check the proof

1. [Sections 1 and 2](main.tex) give the double count and the rational functions $f_i=T_i/D_i$ on the dual lines. The functions have opposite signs at ordinary crossings. The denominator degree is $h_i$, the number of poles counted with multiplicity.
2. [Section 3](dimension.tex) is the main argument. For pairs $(G,U)$ with $G=f_i^2U$ on each line, impose one line after another. At an $s$-fold point, the order $2s-4$ is at least $s-1$ for $s\ge3$. This saves every earlier intersection with its full multiplicity. A determinant with a minimal pair then gives $e(q+2-e)\le2\sum_i h_i$ for the minimal degree $e<q+2$. The proof allows both entries to vanish identically on individual lines.
3. [Section 4](endgame.tex) proves the lower bound without enumeration. A putative counterexample first has $e\le3$, hence only triple points among multiple points, then $e\le2$. The double zeros force both entries to be squares up to scaling. Three crossings give incompatible signs.
4. [Section 5](equality.tex) treats equality without enumeration. For $q\ge11$ this uses another degree count and four-node interpolation. [The small-order proof](smallproof.tex) uses clean points and two elementary identities. At $q=7$ there is exactly one further projective class. Put the subgroup $\{1,2,4\}$ on each side of the coordinate triangle as in the paper. Deleting any one point leaves two disjoint triples.

The geometric argument is self-contained. It does not assume the large-arc criterion in the adjacent directory.

## Reproduction

Use Python 3.10 or later with assertions enabled.

~~~sh
python -B -S rank.py
python -B -S small.py
python -B -S nine.py
~~~

* [rank.py](rank.py) constructs matrices from the original uncancelled binary forms and checks rank losses and the dimension inequality in [31 sample calculations](rank.txt). The matrices use formal coefficients, avoiding the loss of information that could occur by evaluating only at rational points.
* [small.py](small.py) treats the equality search for orders 3, 5 and 7. [nine.py](nine.py) uses the quadratic extension of the field of three elements to check the remaining four-secant case at order 9. The [output](small.txt) counts normalized sets before identifying projective equivalences. The order-seven check explicitly maps all 12 exceptional normalized sets to the subgroup triangle. Both the bound and the classification have proofs without computer search.
* [Lean 4.19.0 verification](lean/README.md) covers the complete minimum in Theorem 1, including sharpness and projective duality. [The final theorem](lean/OddStandard.lean) uses Mathlib's projective points and two-dimensional subspaces of an arbitrary three-dimensional vector space. Its statement uses no project-specific definitions. [TinyClassification](lean/TinyClassification.lean) gives both directions of Section 5 for every odd order in projective coordinates. In particular the same sets minimize the number of odd secants and the number of collinear triples. See the [full kernel replay](lean/equality_replay.txt).

To compile the article without running heads, run Tectonic on [articlebody.tex](articlebody.tex). To add them, use Tectonic, Python, pypdf and ReportLab.

~~~sh
tectonic paper.tex
python art.py paper.pdf Odd-secants.pdf
~~~
