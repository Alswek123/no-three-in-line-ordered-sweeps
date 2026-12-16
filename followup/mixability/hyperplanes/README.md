# Complete mixability on every hyperplane

[Ten-page proof](Hyperplanes.pdf) · [Chinese guide](zh.md) · [Source](Hyperplanes.tex) · [The question in Shmalo's manuscript](https://github.com/yspennstate/projection-complete-mixability/blob/6594850c076ae13d2178b9db1847502ae020d696/main.tex#L398-L402) · [Wang's survey, Open Problem 6](https://sas.uwaterloo.ca/~wang/papers/2015Wang-PS.pdf#page=15)

*16 December 2026. This is a proposed proof for independent review. OpenAI Codex developed the argument and wrote the note in a user-directed investigation.*

## The result

A law is $n$-completely mixable if one can give each of $n$ random vectors that law and make their sum constant. The dependence is free. For centred integrable laws the constant must be zero.

For each $d\ge2$ there is **one centred probability law** on $\mathbb R^d$ such that

* every linear image of rank below $d$ is $n$-completely mixable for **every** $n\ge3$,
* in the original space the law fails to be $n$-completely mixable for **every** $n\ge2$.

One can have full support on the closed unit ball, with all hyperplane projections arbitrarily close to uniform in relative supremum norm. In this version a set of full measure contains no nonempty finite list with zero sum, even with repetitions. Alternatively, one can have an everywhere positive analytic density on all of $\mathbb R^d$ with every exponential-square moment finite.

For failure up to any prescribed finite order one can also have a smooth density positive inside a ball and zero outside it. A symmetric compact example has every proper projection completely mixable at all orders $n\ge2$ and fails at every odd order in the original space.

## The prior question and the change of quantifiers

Yitzchak Shmalo's [Line projections do not determine complete mixability](https://github.com/yspennstate/projection-complete-mixability) gives a planar counterexample for each specified $n\ge3$, including smooth and analytic versions. This already answers the unrestricted implication in Wang's question negatively. The [remark at the end of Section 4](https://github.com/yspennstate/projection-complete-mixability/blob/6594850c076ae13d2178b9db1847502ae020d696/main.tex#L398-L402) asks about **all hyperplanes** in dimensions at least three. A planar example embedded in a higher-dimensional space survives intact on a hyperplane containing that plane, so a new construction is needed.

Pages 2–7 address this higher-dimensional question for a given order. Pages 8 and 9 give the two different examples working at every order simultaneously. An individual projected coupling may depend on the chosen subspace. The result concerns the existence of the individual couplings. It does not classify all extra hypotheses in Wang's question or decide his separate question on uniform measures on convex bodies.

## Why the construction works

1. Start with a sphere in one more dimension and project away one coordinate. Every hyperplane projection in the remaining space is exactly uniform on its ball.
2. On a fixed ball, uniform probability is stable under small centred density changes in supremum norm. On the zero-sum section, the marginal operator on sums of one-coordinate functions is a positive diagonal term plus a compact integral operator. Its kernel consists exactly of linear functions. This gives a bounded correction for every compatible error.
3. Assign one periodic coordinate to every $N$-subset of a large set of labels. A point of type $i$ restricts the coordinates indexed by sets containing $i$. Any $N$ types share a restriction that excludes a zero sum. Any $d-1$ coordinates, on the other hand, affect only a small fraction of types.
4. Pull the phases back by a rapidly oscillating linear map. In any direction the almost stationary frequencies of a finite approximation have rank at most $d-1$. Choose pivot coordinates on this span. Only types using these pivots can spoil the averaging along parallel lines. Their combined contribution is uniformly small. The argument includes the exceptional directions and uses no finite sampling of directions.
5. A small affine adjustment restores mass and mean exactly. Iteration or separation of scales gives the simultaneous assertions.

The [companion note](../triangles) explains the elementary six-vertex construction used for the one-dimensional stability argument. The required special case is also proved directly here.

## Checking the proof

The arguments are analytic. There is no finite data certificate and no numerical tolerance needed to establish the statements. The main checkpoints are the reference coupling and closed-range argument on pages 3–4, the order of choices in the uniform estimate on page 6, the mean correction on page 7 and the probability bound on page 9. The proof has not been verified as a whole in Lean or independently refereed.

To rebuild the document, run [figure.py](figure.py) with ReportLab and compile [Hyperplanes.tex](Hyperplanes.tex) with Tectonic. The figure only illustrates a finite incidence pattern.
