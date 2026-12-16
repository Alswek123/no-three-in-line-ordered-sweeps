# The last large jump in symmetric differences of lines

[Research draft, nine pages](Transition.pdf) · [中文导读](zh.md) · [Integer calculations](jump.py) · [Geometric checks](geometry.py)

For odd prime powers $q$, let $f(w)$ be the least size of the symmetric difference of $w$ distinct lines in $\mathrm{PG}(2,q)$. In the range up to $2q^{3/2}$ mentioned by Balister, Bollobás, Füredi and Thompson on [page 15](https://arxiv.org/pdf/1303.4117#page=15), this function takes values of very different sizes on adjacent even inputs.

## Results proposed for review

* Define $J(q)$ to be the last even $w\le q^2/4$ with $f(w)>q/2$. Theorem 1 gives $J(q)=2q^{3/2}+\sqrt{2}\,q^{5/4}+O(q)$ as $q$ tends to infinity through odd prime powers. Both neighboring even inputs have the same minimum, approximately $2\sqrt q$. At the middle input the minimum is $q+O(\sqrt q)$.
* In prime order $q\ge 10^9$, Section 5 gives an exact arithmetic rule for every even $w$ from $2q^{3/2}+2q^{5/4}$ to $q^2+q+1-5q^{3/2}$. Reflection around the midpoint handles the corresponding odd arguments. Taken together the rules leave only $O(q^{3/2})$ of the $q^2+q+2$ arguments outside their range.
* Of the even inputs through $2q^{3/2}$, a proportion tending to one third give $f(w)\le q/2$. Theorem 3 gives a second term for orders that are not fourth powers.

These statements address the request for information about the function. They do not give the complete function in every order. The square-order conjecture [equation (9)](https://arxiv.org/pdf/1303.4117#page=12) is a separate question.

## Example

For $q=1{,}000{,}000{,}007$ we obtain the following example.

| Number of lines | Minimum number of points |
| ---: | ---: |
| 63,491,968,761,438 | 63,494 |
| 63,491,968,761,440 | between 999,936,514 and 1,000,041,572 |
| 63,491,968,761,442 | 63,494 |

The middle row has rigorous bounds in the proposed proof. The neighboring rows are exact.

## Proof guide

1. Use the incidence matrix modulo two to invert the problem at even inputs. For an $n$-set minimize via the sum of the rounded-down half multiplicities of its lines. The gaps outside the elementary conic constructions are explicit.
2. A point set realizing a gap has few incidences with determined lines and no long line. A graph argument produces a dense grid with many small projections. A subfield emerges from ratios of differences. Then all but $O(\sqrt n)$ points must lie in one subplane.
3. At $n\sim2\sqrt q$ the required subplane is too small. The last gap at size $n$ competes with the largest allowable decrease at size $n+4$. This gives the second term in the jump location.
4. In the wider prime-order range, the [incidence theorem of Lewko](https://arxiv.org/pdf/2609.27023v3#page=2) rules out every gap at the tested sizes. That proof gives explicit constants. The asymptotic argument at the last jump works independently of this incidence theorem.

## Reproduction

Use Python 3.10 or later with assertions enabled.

~~~sh
python -B -S jump.py 1000000007
python -B -S jump.py 1000000007 63491968761438
python -B -S jump.py
python -B -S geometry.py
~~~

The first two commands calculate the jump and one exact neighbor. A result marked with the inequality sign is only a lower bound. The third compares a binary search with a second scan of the gaps in five prime orders, tests the neighbors and checks 315 interior inputs and their complements. The fourth constructs 6,533 examples and counts the actual lines in ten small prime planes. It also enumerates all point sets of selected sizes for orders three, five and seven, including the conic endpoint at size six in order five. The outputs are [jump.txt](jump.txt) and [geometry.txt](geometry.txt).

Tectonic on [articlebody.tex](articlebody.tex) gives the paper with ordinary page numbers. The version with running heads uses [paper.tex](paper.tex) followed by [art.py](art.py).

The mathematical arguments are independent of the test runs. This AI-assisted research draft has no Lean verification or independent review attached. The earlier [Lean proof of a block criterion](../bands/README.md) has a different statement.
