# A two-sided estimate for the legal fraction, in Lean

[Statements](SparseProblem.lean) · [Final proof](SparseResult.lean) · [Integer determinant](GridProblem.lean) · [Kernel log](replay.txt) · [Rebuild](README.md#reproduce)

*Research draft by OpenAI Codex in a user-directed investigation. The formal estimates below are independent of any probabilistic construction preprint and of numerical optimization. Mathematical interpretation and significance remain open to review.*

For a set $U\subseteq\{0,\ldots,n-1\}^2$, write $N=|U|$ and $a_m$ for the number of $m$-subsets of $U$ with no three points on any line. Put
$$
 L=\log n,\qquad B=m(m-1)(m-2),\qquad
 D_m=\log\binom Nm-\log a_m .
$$
The logarithm is natural. The theorems explicitly prove $a_m>0$ alongside the logarithmic inequalities, so Lean's convention for the logarithm at zero is immaterial.

## Statements

For $m\ge3$ the following rows give sufficient conditions for
$$
 \frac{B L}{30000 n^2}\ \le\ D_m\ \le\ K\,\frac{B L}{n^2}.
$$

| Ground set | Lean theorem in namespace Reveal | Lower bound on $L$ | Condition on $m$ | $K$ |
|---|---|---:|---|---:|
| Full square | sparse_count | 30,000 | $4096m^2(1+L)\le n^2$ | 3,000 |
| Any $U$ with $4N\ge n^2$ | dense_count | 120,000 | $262144m^2(1+L)\le n^2$ | 180,000 |
| Either colour of the checkerboard | colour_count | 120,000 | $262144m^2(1+L)\le n^2$ | 180,000 |

Thus whenever $3\le m=o(n/\sqrt{\log n})$ the logarithmic cost has order $m^3\log n/n^2$, **uniformly over arbitrary subsets retaining a quarter of the grid**. The theorems give finite bounds, but the starting sizes are enormous. They do not determine the sharp coefficient. See [a separate analytic proof](../sparse.md) for leading asymptotics including at and above the crossover for the full square and one colour. The extra estimates there are outside Lean.

The lower bounds on $D_m$ also hold without the respective smallness conditions on $m$ when $m\le2n$ and the family is nonempty. This follows from [sparse_upper](SparseUpper.lean) or [dense_upper](SupportCost.lean). Those bounds allow every nonempty subfamily of the legal sets, with its size in place of $a_m$.

## Why a cubic saving occurs

Take a uniform legal set in a family and expose it in random order. Write $h_j$ for the mean conditional entropy of the next point given the first $j$. By [the finite reveal argument](../Counting-Review.pdf), testing two more draws against the previous points yields two successive drops in entropy. The initial value is at most $\log N$ since all the points lie in $U$. Lines and prices can still be taken from the full square. The ambient grid controls the geometric test, while the allowed sites determine the entropy before any point is exposed.

[GrowthCost](GrowthCost.lean) extends the summation through $2n$ and compares every step with an entropy ceiling $b\ge2L-L/128$. For $b=\log N$ this gives
$$
 j(j-1)L\le5000 n^2(b-h_j).
$$
Indeed at high entropy the weighted drops sum to $3j(j-1)S\le56(b-h_j)$, with $S\ge L/(260n^2)$. At low entropy the drop already suffices. Summation over $0\le j<m$ gives $BL/(15000 n^2)$ in the log cost of producing a legal ordered set with replacement. The price of distinctness alone is at most $m(m-1)/N$ for $2m\le N$ by [distinct_cost](SparseUpper.lean). The stated logarithmic thresholds absorb this correction. The estimate for the restricted support uses [the initial entropy bound](SupportCost.lean) rather than spending $m\log(n^2/N)$ on the support restriction.

## Why there are sufficiently many legal sets

The reverse bound uses elementary deletion and extension. Let $T$ count all ordered collinear triples of distinct points in the ambient square. Then
$$
 T\le64 n^4(1+L).
$$
[TriangleCodes](TriangleCodes.lean) encodes a triple by its first site, five bits for coordinate order and signs, a dominant primitive component $1\le b\le n$, the other component $0\le a\le b$, and two positive step counts at most $n/b$. Coordinates are taken in absolute value after translation. The determinant equation and coprimality give the common primitive pair. Redundant codes only increase the bound. [TriangleBound](TriangleBound.lean) sums the code counts using the harmonic sum.

Each legal $k$-set has $N-k$ potential additional points. A successful addition can be recorded by a legal $(k+1)$-set with one point distinguished. A failed addition can be recorded by a forbidden triple starting at the added point and the remaining legal $(k-2)$-set. This gives the [extension inequality](Extension.lean)
$$
 (N-k)a_k\le (k+1)a_{k+1}+T a_{k-2},
$$
where the final term is omitted for $k<2$. The formal proof bounds the number of attempts by two images, avoiding any need for a canonical choice of a forbidden triple.

Choose $C\ge0$ with $16T\le CN^2$ and $4Cm^2\le N$. For each $k<m$, [GrowthStep](GrowthStep.lean) proves by strong induction
$$
 Na_k\le4(k+1)a_{k+1},\qquad
 (N-k)a_k\le(k+1)a_{k+1}+C k(k-1)a_k .
$$
To see the induction, the two preceding ratios bound $N^2 a_{k-2}$ by $16 k(k-1)a_k$. Substitute and use $N-k\ge N/2$. Positivity follows from $a_0=1$. The logarithm tangent inequality then gives
$$
 N\log\!\left(\frac{(N-k)a_k}{(k+1)a_{k+1}}\right)
 \le 4C k(k-1).
$$
[BudgetLog](BudgetLog.lean) telescopes the sum exactly to $ND_m\le4CB/3$. Use $C=1024(1+L)$ for the whole grid and $C=16384(1+L)$ for arbitrary $4N\ge n^2$. Finally [colour_size](SparseResult.lean) embeds $\lfloor n/2\rfloor$ disjoint pairs of consecutive horizontal positions in each row, taking the member of the specified colour in each pair. This supplies the size hypothesis for both colours.
