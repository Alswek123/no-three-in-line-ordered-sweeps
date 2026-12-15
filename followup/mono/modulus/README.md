# A rectangle construction and a residue obstruction

*Research draft, 15 December 2026. OpenAI Codex, in a user-directed investigation. The results in this file are formalized in Lean. The further bounds in the two linked notes are proposed arguments for review.*

Write $\alpha=1.5768233968738\ldots$ for the middle real root of $401z^3-1744z^2+2240z-768$. We work on a single colour of $\{0,\ldots,n-1\}^2$ and impose a capacity of two on **each level** of $x,y,x+y,x-y$. Every set in [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) has these four properties. Arbitrary other directions play no role below.

## Results

**Rectangle theorem.** On a $q$ by $q+1$ board, for either colour, the number $K$ of chosen sites satisfies

$$
 K < (q+\tfrac12)\alpha-\frac{1}{6000\sqrt{2q+1}}.
$$

**Modulus theorem.** Take any odd integer $3\le p\le n$. Let $N$ be the number of distinct residue pairs occupied by $S$ modulo $p$. Put $q=\lfloor n/p\rfloor$, $r=n-qp$ and $\tau_q=1/(6000\sqrt{2q+2})$. Then

$$
 |S|\le \alpha n-p\tau_q+q\alpha(N-p)_+ . \tag{1}
$$

This includes arbitrary composite moduli and arbitrary patterns of coincidences among residue projections. There is **no arc condition** on the reduction. In particular, if $p$ is comparable in size to $n$, occupying only $p+o(p)$ residues forces a linear loss. For example, with $n=10p$ and $N\le p$ the loss is at least $p/(6000\sqrt{22})$. For $p=o(n)$ the saving in (1) at $N\le p$ is smaller than linear.

Two further results with different ranges are [a one-percent extension](one-percent.md) and [a bound using connected components](components.md). These use additional analysis outside Lean. They leave the unrestricted integer conjecture open.

## 1. Turning one rectangle into a square

View each point $(i,j)$ as an edge between its two coordinate levels. The bipartite graph has maximum degree two. Give the edges two colours by alternation on paths and even cycles. Thus at most one point of each tag uses any fixed value of either coordinate.

For a point, take $u=(2i+1,2j)$, swapping the coordinates for one of the tags. Put both $u$ and its half-turn $(2q,2q)-u$ on the $(2q+1)$-square. They have odd coordinate sum.

* Among the direct images, equality of one coordinate determines the tag by parity. The tag rule then determines the original point. The same argument works among the half-turns. So each axial level is used at most twice.
* Before swapping or turning, the centred sum and difference are $2(i+j-q)+1$ and $2(i-j)+1$. **Each expression has a fixed odd residue modulo four** because $i+j$ has fixed parity. Swapping preserves the sum and negates the difference. Turning negates both.
* Consequently, equality of two final sums forces equality of their original sums and the same turn bit. Equality of two final differences forces equality of the original differences, since the two signs are distinguished modulo four. For each original point the two copies have opposite nonzero differences. Thus either kind of diagonal has capacity at most two. The sum test and the axial test together also give injectivity on the doubled set.

Apply the [strict square bound](../../checkerboard/wide/signed.md) to these $2K$ distinct points. Its sole exception here is $2q+1=5$, where a monochromatic $2$ by $3$ rectangle has only three sites.

This construction preserves precisely the four required capacities. It does not certify the absence of triples of other slopes in the output.

## 2. A charge that survives repeated residues

A residue pair $b=(a,d)$ in the range $0\le a,d<p$ indexes the block $(a+pi,d+pj)$. Write $X_b=[a<r]$ and $Y_b=[d<r]$. The local indices belong to a $(q+X_b)$ by $(q+Y_b)$ rectangle. Oddness of $p$ gives the fixed local colour $(e-a-d)\bmod 2$. Each local level maps into one physical level of the corresponding form.

Suppose a number $z_b$ assigned to each occupied block is at most its population and obeys

$$
 z_b\le A+c(X_b+Y_b),\qquad A\ge q+1,\quad 0\le c\le A .
$$

Then

$$
 \sum_b z_b\le AN+2cr. \tag{2}
$$

Indeed, for one value of $a$, put $X=[a<r]$. Sum $z_b-A+cX-cY_b$ over the $k$ incident blocks. If $k\le1$, the result is at most $2cX$. For $k\ge2$, together the blocks use only $q+X$ physical levels of the first coordinate. Their contribution is at most
$2(q+X)-k(A-cX)\le 2cX$.
Sum over all $a$, then interchange the coordinates and average.

For $q\ge2$ outside $\{4,5\}$, apply the rectangle and square bounds to take $z_b$ equal to the population, $A=q\alpha-\tau_q$, $c=\alpha/2$. The conditions for (2) hold already at $q=2$. This proves (1) on this range.

## 3. The exceptional scales

For $q=1$ a block has at most $1+X_b$ points by local parity. Its population is at most two. The excess over one per occupied block is bounded by half the population in the $r$ long residue columns, at most $2r$. Thus
$|S|\le\min(2N,N+2r)\le4(N+r)/3$.

For $q=4,5$, call a block exceptional if it is $5$ by $5$ with odd local colour and eight chosen points. The four possible odd sums show that eight is an upper bound there. On the even colour the strict square estimate gives at most seven. In a $4$ by $5$ rectangle the upper bound is six. For the even colour give weights $1,2,1$ to first-coordinate levels $0,2,3$, weights $1,2$ to sums $2,4$, and weights $1,2$ to differences $-2,0$. Each site costs at least three, with a total budget of twenty. Reflection in the short coordinate covers the other colour.

Subtract one from the population of each exceptional block to form $z_b$. At $q=4$ use $(A,c)=(6,1/2)$ in (2), and at $q=5$ use $(7,1)$. The mixed $5$ by $6$ bound of eight follows from the rectangle theorem.

The exceptional indices themselves are nonattacking queens of one colour. If two shared an axial level, their sixteen points would use at most five physical levels of capacity two. If they shared a sum or difference, they would use at most four. The colour follows from the prescribed local parity. The indices lie in a square of side $t=r$ at $q=4$ and $t=p-r$ at $q=5$, with equal translations in both coordinates. Assign weight two to each queen and use the [four-direction fractional bound](../../checkerboard/lean/GridUpper.lean). There are at most $\alpha(t+1)/2\le0.79(t+1)$ such blocks. This proves

$$
\begin{aligned}
 q=4:\quad |S|&\le6N+1.79r+0.79,\\
 q=5:\quad |S|&\le7N+0.79p+1.21r+0.79 .
\end{aligned}
$$

For $p\ge9$ both imply (1) by $1.5768<\alpha$. For $p<9$ these cases have $6\le n\le48$. The square estimate and $\alpha<41/26$ give $26|S|\le41n-1$. The lower bound on $\alpha$ finishes the comparison.

## Proof files

* [Matching](../../checkerboard/lean/Matching.lean) gives a common two-colouring for two systems of pairs. [DoubleMap](../../checkerboard/lean/DoubleMap.lean) and [Doubled](../../checkerboard/lean/Doubled.lean) implement the construction. [RectangleGap](../../checkerboard/lean/RectangleGap.lean) gives the mean-side bound.
* [AxisCharge](../../checkerboard/lean/AxisCharge.lean), [ResidueBox](../../checkerboard/lean/ResidueBox.lean) and [StripeCap](../../checkerboard/lean/StripeCap.lean) handle overlapping projections and local coordinates. [Ordinary](../../checkerboard/lean/Ordinary.lean) treats the regular cases.
* [FourFive](../../checkerboard/lean/FourFive.lean), [Queens](../../checkerboard/lean/Queens.lean) and [Exceptions](../../checkerboard/lean/Exceptions.lean) cover the exceptional local sizes. [AllQuotients](../../checkerboard/lean/AllQuotients.lean) combines the bounds.
* [Modulus](../../checkerboard/lean/Modulus.lean) states both the determinant version at $N\le p$ and the four-direction version with a real excess allowance. See the [build and kernel replay instructions](../../checkerboard/lean/README.md).
