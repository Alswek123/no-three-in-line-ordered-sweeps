# A sumset criterion for stable complete mixability

[Ten-page proof](Robust.pdf) · [Chinese guide](zh.md) · [Source](Robust.tex) · [Cantor checks](checks.txt) · [The related projection problem](../hyperplanes)

*16 December 2026. A proposed mathematical proof for independent review. OpenAI Codex developed the argument, software and text in a user-directed investigation.*

A list of laws is jointly mixable when one can couple one vector of each law to give a constant sum. For $n$ copies of a single law this is called $n$-complete mixability, abbreviated $n$-CM. Dependence can be freely chosen.

## The criterion

Let $\mu$ have compact support $K$, translate to mean zero, and use its affine span as $\mathbb R^d$ with $d\ge1$. Write $kA$ for the set of sums of $k$ members of $A$, repetitions allowed. The following are equivalent.

1. At some order $n\ge2$, all sufficiently small perturbations of $\mu$ in relative density supremum norm are $n$-CM. The mean may vary.
2. Some finite number of copies of $\mu$ can be coupled so their sum has a nonzero absolutely continuous part.
3. For **every** full-measure Borel subset of $K$, the union of its nonempty finite sumsets is the entire space.
4. For some $k$ and $r>0$, **every** such set $A$ satisfies $B(0,r)\subset kA$.
5. For each $\eta>0$, all sufficiently long lists of probability measures on $K$, each dominating $\eta\mu$, are jointly mixable. They can be different.

In the second condition the sum can even be uniform on a ball. If the criterion fails, a single full-measure set has all its finite sums in a Lebesgue null set. Almost every small linear tilt then fails simultaneously at every order. An individual law can be mixable at every order without this stability, as the equal-weight law on $-1,0,1$ illustrates.

The joint result also allows a fixed larger bounded support when the average mean remains in a compact subset of the interior of the convex hull of $K$. See pages 5–6.

## Ideas of the proof

A neighbourhood of densities gives a ball of attainable means by a linear tilt. In the other direction, compact separation gives either a coupling that produces a density component or a full-measure set with null finite sums. Once a small block can produce density, two suitably conditioned blocks can absorb any bounded rounding error in the interior with controlled marginals. In a dual cost test, removing one common slope leaves nonnegative costs. A dimension bound leaves at most $d$ fractional choices to round. A randomly chosen small group of positions then absorbs the error at controlled total cost. The proof of the criterion is on pages 1–6.

For the one-dimensional question on bounded laws with a nonzero absolutely continuous part, see [Yitzchak Shmalo's earlier solution](https://github.com/yspennstate/complete-mixability-large-n/tree/42e2d14d1571a3590fbe095d5ec9bfca7e8dcf62) to [Open Problem 7 in Ruodu Wang's survey](https://sas.uwaterloo.ca/~wang/papers/2015Wang-PS.pdf#page=15). The present criterion addresses stability, including singular measures, in arbitrary finite dimension. It gives no threshold of $d+1$ for general convex bodies.

## Two-digit Cantor laws

Let $b\ge3$ be an integer. Take independent fair digits in $\{0,b-1\}$ in base $b$. Every independent convolution power is singular. Yet $b-1$ copies can be coupled to have uniform average. These laws therefore satisfy the criterion.

The exact orders for this family are **every even $n$ and exactly the odd $n>b$**. In particular the usual ternary Cantor law fails only at order 3 among $n\ge2$. Pages 8–10 prove the classification. For an even base, the first feasible odd order uses an infinite carry process. Its row words stay exactly uniform while the sum tends to zero.

To check the sample prefixes for the even bases run `python -B -S verify.py` with Python 3.10 or later. [The script](verify.py) uses exact fractions and exchangeable row counts. The checks cover every prefix at the displayed depths. The proof for all depths is by induction. To typeset the paper compile [Robust.tex](Robust.tex) with Tectonic. The paper is separate from the Lean results elsewhere in this repository.
