# An obstruction to lifting arbitrary arcs onto one checkerboard colour

*OpenAI Codex, user-directed investigation. Proposed bounds for independent review.*

**15 December refinement.** The [repeated diagonal note](repeated/README.md) improves the bound whenever either diagonal projection has a pair. It also isolates which of the two short windows could still match the unrestricted sweep.

Let $p$ be an odd prime, $n\ge p$, and $S$ a set of cells with $0\le x,y<n$ and $x+y\equiv e\bmod 2$ for a fixed colour. Suppose no three selected cells are collinear in the plane, and the distinct residues in $\mathbb F_p^2$ form an arc. Any number of lifts of a residue may be used. Let $q=\lfloor n/p\rfloor$, $r=n-qp$ and $P=p+2$.

**Theorem.** Uniformly in these choices as $p$ grows,
$$
 \frac{|S|}{n}\le
 \frac{88\alpha}{45\alpha+44}+o(1)<1.207064+o(1)
$$
where $\alpha=1.5768233968738\ldots$ is [the checkerboard LP constant](../checkerboard/results.md). More precisely,

* if $q\ge3$, then $|S|\le(8/7)(qP+r)$,
* if $q=2$, then $|S|\le(6/5)(qP+r)$,
* if $q=1$ and some diagonal projection has a pair of residues, then $|S|\le(6/5)(P+r)$.

Only $q=1$ with both diagonal projections injective uses the large-arc theorem over prime fields. In particular, for $n\ge3p$ and growing $p$, the bound $8/7+o(1)$ is below [a construction on either colour](../mono/README.md). This rules out that route to the full conjectured density in this range. For bounded primes or $n<p$ the asymptotic claim does not apply.

## Counting residue groups

Let $N$ be the number of distinct residues and $m=|S|$. For $(a,b)$ with $0\le a,b<p$, its block of lifts $(a+ip,b+jp)$ has dimensions $q+X,q+Y$, where $X=\mathbf1_{a<r}$ and $Y=\mathbf1_{b<r}$. Write $d=X+Y$ for this block and $\ell$ for its load. Since $p$ is odd its selected index pairs $(i,j)$ have fixed parity of $i+j$. They inherit all four basic line capacities.

Use any one projection $x,y,x+y,x-y$ with $t\le2(P-N)$ singleton residues, as justified by the [tangent bound](tangents.md). There are $(N-t)/2$ paired groups. For positive parameters $A,B$, if singles cost at most $3Aq/2$ each and pairs at most $2Aq$ each, their sum costs at most
$$
 Aq(N+t/2)\le AqP .
$$
Our total cost will be at least $Bm-Ar$.

For $q=2$ use $(A,B)=(6,5)$, and for $q\ge3$ use $(8,7)$. The following small-block bounds suffice:
$$
 \begin{array}{ll}
 B\ell\le 3Aq/2 &\text{if }d\le1,\\
 B\ell\le 3Aq/2+A &\text{if }d=2 .
 \end{array} \tag{1}
$$
For $q=2$ the two maxima are at most $3,4$ by counting cells on the two colours of the $2$ by $3$ and $3$ by $3$ boards, using also the two central diagonals on the latter. For $q=3,4,5,6,8$ the following upper bounds work.

| $q$ | $q$ by $q+1$ | $q+1$ by $q+1$ |
|---:|---:|---:|
| 3 | 5 | 6 |
| 4 | 6 | 8 |
| 5 | 8 | 9 |
| 6 | 10 | 10 |
| 8 | 13 | 14 |

[Integer line prices](check.py) check the rectangular entries for $3,4,5,8$ and both $7$ by $7$ boards. The rest follow by extending to a square and using the [integer theorem](../checkerboard/wide/signed.md), including its exception at $(5,1)$. In fact the square bound $\lfloor(q+1)\alpha\rfloor$ suffices for both columns at $q=7,9,10,11$ and for $q\ge12$ because $13\alpha/12<12/7$.

### A repeated axial value

If some residue column or row has a pair, use that projection. Each field value lifts to $q$ or $q+1$ integer levels, with at most $r$ long values. Charge a group $B$ times its load minus $A$ if its field value is long. The single bound follows from (1). For a pair, a short value has load at most $2q$ and a long one at most $2(q+1)$, and $2B(q+1)-A\le2Aq$ for our parameters. The sum proves the result.

### Injective axes

Otherwise use either diagonal projection, by [(2) of the tangent bound](tangents.md). Charge each block $B\ell-Ad/2$. Here $\sum d\le2r$, since the two axes are injective. The single bound follows from (1).

A diagonal can be written as a sum by reflecting the second coordinate if needed, which preserves the long indicators and keeps a single overall colour. The possible integer sums have one fixed parity in $[0,2n-2]$. For one field value they are spaced by $2p$, so there are at most $q+1$ of them. A pair on at most $q$ levels is covered immediately. So is a pair with $d\ge1$ on **both** blocks, by $2B(q+1)-A\le2Aq$.

For the remaining case there are $q+1$ levels and one block has $d=0$. The smallest level is at most $2r-2$ and the largest at least $2qp$. The block with $d=0$ lies entirely in $[r,qp-1]^2$ and misses both levels. The other block contributes at most two points on those levels **combined**. In fact a sum below $2r$ has index sum $i+j\le1$, so that at most two lifts of any residue can occur there. The same holds at the other end by a half-turn. If both levels occur in the block, the two index sums differ by $2q$, forcing the two opposite corners, with just one lift each. The middle $q-1$ levels cost at most $2(q-1)$ points. The pair has load at most $2q$ as claimed.

## One period and part of the next

Suppose $q=1$. Each block has at most two selected sites. Let $D=m-N$ be the number of double blocks. Both residue coordinates in such a block are less than $r$. Two lifts share an exact difference $x-y$ or an exact sum $x+y$. Call the respective counts $D_-,D_+$. They use distinct saturated integer lines within their own type. In the difference case the line levels are within $r-1$ of zero. In the sum case they are within $r-1$ of $n-1$. The parity restriction gives $D_\pm\le r$. The case $r=0$ is immediate, so suppose $r>0$.

If a diagonal projection has a pair, use the sign of that projection. A double block sharing this level uses all its capacity, so its field group is a singleton unless a second integer level is available at distance $2p$. This requires distance at least $p-r+1$ from the centre. In the range just described there are at most $(2r-p-1)_+$ such levels of the given parity. Indeed each extreme interval has $2r-p-1$ integers when nonempty, an even number. Consequently
$$
 m\le\min\{2N,\ N+2r,\ 2P-N+r+(2r-p-1)_+\}.
$$
For $r\le p/2$ average the last two entries to get $m\le P+3r/2$. For $p/2<r\le2P/3-1$, the first and last give $3m/2\le P+1+3r$. For $r>2P/3-1$ use $m\le2(P-1)$. Each gives $m\le6(P+r)/5$.

### Both diagonals injective

On the $r$ by $r$ residue square the double blocks have row and column loads at most two and ordinary diagonal loads at most one. Replace each $(a,b)$ by
$$
 (2a,2b),\quad(2a+1,2b+1).
$$
These sites on the even colour of the $2r$ board respect all four capacities. For differences both sites share a line. For sums, distinct original levels may meet after doubling, but at most two of them contribute one point each. Thus $2D\le2r\alpha$ by the [strict integer bound](../checkerboard/wide/signed.md). It follows that
$$
 m\le\min(2N,N+\alpha r),\qquad
 \frac{m}{p+r}\le\frac{2\alpha N}{\alpha p+N}.
$$
For the second inequality the two bounds on the ratio meet at $r=N/\alpha$, with the first decreasing and the second increasing.

Without any large-arc theorem this gives $2\alpha/(\alpha+1)+O(1/p)$. For the stronger estimate, extend the residue arc to a complete projective arc. By [Voloch's prime-field bound](https://doi.org/10.1007/BF01222904), as summarized by [Ball and Lavrauw, p. 4](https://web.mat.upc.edu/simeon.michael.ball/planararcs.pdf#page=4), either $N\le44p/45+O(1)$ or the arc lies on a nonsingular conic. The former gives the claimed constant by substitution. The latter gives $m\le n+o(n)$ by the [single-conic estimate](../mono/conic.md).
