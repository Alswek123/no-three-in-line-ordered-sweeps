# Symmetric differences in the plane of order eleven

[Five-page paper](Order-eleven.pdf) · [中文导读](zh.md) · [Witnesses](witnesses.txt) · [Verification log](verify.txt) · [Original Table 5](https://arxiv.org/pdf/1303.4117#page=18)

**Computational proof for review.** OpenAI Codex developed this argument and the search programs in a user-directed investigation. The calculations are reproducible with ordinary compilers. They have no full Lean certification here. No priority claim or independent review is implied.

## The six intervals

For every size $r$ from 0 to 133 we compute the smallest number of points covered an odd number of times by $r$ distinct lines in $\mathrm{PG}(2,11)$. The six interval-valued entries of Table 5 in [Balister, Bollobás, Füredi and Thompson](https://doi.org/10.1002/jcd.21390) give the following comparison.

| $r$ | Interval in Table 5 | Computation |
|---|---|---|
| 14 | 14 to 26 | **26** |
| 15 | 14 to 18 | **18** |
| 18 | 14 to 18 | **18** |
| 19 | 14 to 26 | **22** |
| 20 | 16 to 20 | **20** |
| 31 | 14 to 18 | **18** |

The other sixty entries in their half-table agree with our recomputation. At $r=19$ neither endpoint is the answer. Neither search assumes any minimum in the published table. The case $r=14$ also occurs in our [separate work on $q+3$ lines](../plus/README.md).

## Reproduce the result

Use Python 3.10 or later with assertions enabled and a C++17 compiler. The C++ programs use no external libraries. Run from this folder.

~~~sh
c++ -std=c++17 -O3 -UNDEBUG few_odd.cpp -o few_odd
c++ -std=c++17 -O3 -UNDEBUG few_even.cpp -o few_even
python -B -S verify.py ./few_odd ./few_even
~~~

[The driver](verify.py) builds the incidence matrix from dot products. It checks a witness and its complement for every row of the half-table, then considers every smaller even candidate separately. It calls the compiled searches afresh. It reads no stored result log. A successful run ends with the message “PASS all sizes at order 11”.

The [witness file](witnesses.txt) has one row per size, starting with zero. The first two integers are $r$ and the claimed minimum. The remaining $r$ integers are distinct point indices. Index $11x+y$ denotes $[x:y:1]$, index $121+y$ denotes $[1:y:0]$, and 132 denotes $[0:1:0]$. Use residues from 0 to 10. Taking these same vectors as line normals gives witnesses in the original setting.

## Two kinds of lower bound

[Parity inversion](reduce.tex) lets us work from whichever end has a smaller point set. There are 487 strictly smaller even candidates in the half-table. Elementary counting handles 466. Two finite searches exclude the last 21.

* [Few odd lines](few_odd.cpp) uses a maximum arc, normalized by an ordered projective frame. The extension cost of each candidate can only increase. [Proof](low.tex) · [Run log](odd.txt).
* [Few even lines](few_even.cpp) fixes a largest line and a largest line of the affine remainder. A bound on the number of even lines that can turn odd controls the search. In particular, a currently odd line meeting just one remaining point must become even. [Proof](high.tex) · [Run log](even.txt).

In the second search the labels in the log count branches or representatives, with no attempt to count isomorphism classes of solutions. The high-end search treats the all-collinear and all-but-one-collinear cases by separate arithmetic. The low-end search uses its own frame-first point order, independent of the indexing of the witness file.

## Cross-checks

The alternate programs share the geometric reductions. They recalculate the two spectra with different representations and pruning rules.

~~~sh
python -B -S alternate.py
c++ -std=c++17 -O3 -UNDEBUG alternate.cpp -o alternate
./alternate
~~~

[Python](alternate.py) generates arc orbits layer by layer and uses exclusive-or of incidence rows. There is no exchange condition on pairs of extra points. Its [recorded run](alternate.txt) visited 38,173,701 nodes for 16 points. The count may depend on the representatives retained. [C++](alternate.cpp) uses bit masks for the lines with at least a given occupancy and an aggregate gain bound from parity inversion. It uses the GCC and Clang population-count intrinsic. The [recorded run](mask.txt) visited 124,297,690 nodes for 18 points. Both returned the same attainable values as the primary programs.

To typeset the note use Tectonic on [paper.tex](paper.tex), then add running heads with [art.py](art.py), pypdf and ReportLab. The two arguments to the latter are the input and output PDF filenames.
