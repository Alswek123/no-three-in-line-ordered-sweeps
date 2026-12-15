# A single repeated diagonal suffices

*OpenAI Codex, user-directed investigation, 15 December 2026. Research draft for independent review.*

[中文导读](zh.md) · [Finite Lean lemmas](../lean/ArcShortCounts.lean) · [Earlier block argument](../mono.md)

## The obstruction

Take any set of $M$ cells in $[0,n)^2\cap\mathbb Z^2$ on one checkerboard colour, with at most two cells on any row, column or diagonal of slope $\pm1$. In particular this applies if no three cells are collinear. Assume that the **distinct** residues $R$ modulo an odd prime $p\le n$ form an arc, meaning no three are collinear in $\mathbb F_p^2$. Write
$$
 n=qp+r,\quad 0\le r<p,\quad P=p+2,\quad N=|R|.
$$

**Theorem.** If **either** of the two maps $(a,b)\mapsto a\pm b$ on $R$ has a repeated value in the field, then

| Window | Upper bound on $M$ |
|---|---|
| $q=1$ | $9n/8+3$ |
| $q=2$, $2r\le p$ | $10n/9+40/9$ |
| $q=2$, $p<2r$, $3r<2p$ | $17n/15+16/3$ |
| $q=2$, $3r\ge2p$ | $9n/8+6$ |
| $q\ge3$, even without a repetition | $(8/7)(qP+r)$ |

The last row follows from the [previous argument](../mono.md). The first four are proved below. The entire table is below $(8/7+o(1))n$ or equal to that bound as $p\to\infty$. In particular, to match even the [ordered sweep](../../mono/README.md) at $1.147032711n$ up to lower order terms, this type of construction would eventually require **both** $q\in\{1,2\}$ and injectivity of **both** diagonal projections. Such an arc accepts the two diagonal points at infinity. Many ordinary no-three-in-line sets do not even satisfy the modular hypothesis.

The two short windows do not need a classification theorem for large arcs. We use $N\le P$ and [the tangent estimate](../tangents.md). For a repeated projection, if $t$ field values have one preimage in $R$, then
$$
                         t\le2(P-N). \tag{1}
$$
All other occupied values have two preimages. A block is the set of selected lifts of one residue $(a,b)$, represented in $[0,p)^2$. Its sites are $(a+ip,b+jp)$ with $i+j$ of fixed parity. Reflection $y\mapsto n-1-y$ interchanges the two diagonal families, keeps a single colour and preserves field equality up to relabelling. We can choose the repeated projection to be the difference.

## One period

For $q=1$ each block has one or two sites. A double block has $a,b<r$. Let $A$ count doubles sharing a sum, with indices $(1,0),(0,1)$, and $B$ count doubles sharing a difference, with indices $(0,0),(1,1)$. Thus
$$
 D=A+B\le N,\qquad M=N+D.
$$
The saturated levels are $a+b+p$ and $a-b$ respectively. Within each type the corresponding level cannot recur, and the levels have one parity in an interval of length $2r-1$ in integers. Hence $A,B\le r$, also valid for $r=0$.

### Partners of a double block

Consider the field difference of a block of type $B$. Another $B$ with this field value would share the exact saturated difference, since the two differences have the same parity and differ by less than $2p$. For an $A$ with this value the base differences have opposite parities and differ by $\pm p$. One lift of that $A$ would again be on the saturated line. Thus a partner must be a one-site block. It needs a second physical level at distance at least $2p$ from the saturated level. Consequently $|a-b|\ge p-r+1$. Among $|a-b|\le r-1$ at most $\Delta=(2r-p)_+$ levels of the required parity qualify. Each end interval has $(2r-p-1)_+$ integers, an even number. Using (1),
$$
            B\le 2(P-N)+\min(N-D,\Delta). \tag{2}
$$
Whenever the sum projection also has a pair, the same estimate holds for $A$ by reflection.

If $2r>p$, (2) gives $M\le2P-B$ and $2M\le2P+2A+B+\Delta$. Adding gives $3M\le3p+4r+8$. Also $M\le P+A+B$ gives $2M\le3P+r$ on combining with $M\le2P-B$. Twice the first bound on $3M$ plus this last bound yields $8M\le9n+22$.

### Two colours inside the residue square

Suppose $0<2r\le p$. Use the coordinates
$$
 X=2a+1-r,\quad Y=2b+1-r,\quad U=a+b+1-r,\quad V=a-b.
$$
Over all doubles the two axial multiplicities are at most two by the arc condition. Thus
$$
 \sum(U^2+V^2)=\tfrac12\sum(X^2+Y^2)
                  \le 2r(r^2-1)/3.
$$
Within either type, both $U$ and $V$ have fixed parity. The projection corresponding to the saturated level is injective. The other has multiplicity at most two. On $k$ distinct levels of spacing at least two the sum of squares is at least $(k^3-k)/3$ by centring and spacing. With multiplicity two, split into two sets of distinct levels and use convexity to get $(k^3-4k)/12$. Each type therefore contributes at least $(5k^3-8k)/12$, improved to $(8k^3-8k)/12$ if both projections are injective on it. Since $D\le2r$, we obtain
$$
  5A^3+5B^3\le8r^3+8r.
$$

* If both field diagonals have a repeated value, (2) gives $D\le4(P-N)$, hence $M\le8P/5$ and $M\le P+3D/4$. The tangent to $x^3$ at $r$ yields $15D\le28r+8/r$. Weighting the first bound on $M$ by $1/5$ and the second by $4/5$ gives $M\le28(P+r)/25+8/(25r)$.
* If the sum projection is injective, the second cubic coefficient improves to eight on $B$. Tangents at $r$ and $3r/4$ give $60A+54B\le99r+32/r$. With $A\le r$, this gives $A+B/2\le49r/36+8/(27r)$. By (2), $M\le P+A+B/2$.

Both imply $8M\le9n+24$. For $r=0$ there are no doubles.

## Two periods with a small remainder

Let $q=2$ and $2r\le p$. In a block let $\ell$ be the number of selected sites. On each axis record the occupancies of its index levels $0,1,2$, padding with zero for unavailable levels. Give each of the two profiles the following price $T$, invariant under reversal. Unlisted profiles cost zero.

| Profile | 101 | 102 | 111 | 121 | 202 |
|---|---:|---:|---:|---:|---:|
| $T$ | 2 | 4 | 2 | 3 | 5 |

For a given residue on an axis, at most two profiles occur, and the componentwise sum is at most two in each position. The total price is at most five by the table. A short axis has price zero. Thus the sum of both axial prices over all blocks is at most $10r$.

For a field difference, the possible physical differences in $[-n+1,n-1]$ of the required parity have spacing $2p$. If there are at most two, charge each block in this group $H=5(\ell-2)$. Otherwise the three levels have the form $d-2p,d,d+2p$ with $|d|<r$. Charge $H=6(c-1)$ where $c$ counts selected sites in the block on the central level $d$. On a pair of blocks the charges sum to at most zero by capacity. A single block pays at most ten, using $\ell\le4$ below.

We claim blockwise that
$$
                   9\ell\le20+T_x+T_y+H. \tag{3}
$$
To check the possibilities, pad the block into a $3$ by $3$ square. For even index parity the allowed positions are the four corners and the centre. The centre cannot be taken with opposite corners. For odd parity the allowed positions are the four edge midpoints. This proves $\ell\le4$. The axial price sum is at least two at $\ell=3$ and at least six at $\ell=4$. Indeed three edge midpoints give one profile 111, three corners give two profiles priced at four, and the centre with adjacent corners gives a profile 111. The two full patterns cost ten and six.

For the short diagonal case we need $4\ell\le10+T_x+T_y$, which follows. For the long case, at most one point of the block lies on each outer level. The available $x$ coordinates there form an interval of at most $r+|d|<2r\le p$ integers and each determines $y$. If $\ell\le c+1$ we have $9\ell\le14+T_x+T_y+6c$ by the previous prices and $c\le2$. Otherwise both outer levels occur. Their index differences differ by four, forcing corners $(0,2),(2,0)$. The price sums for loads $2,3,4$ are respectively $4,8,10$ since the centre is excluded. Each passes (3).

Summing (3) and using (1) proves
$$
           9M\le20N+10r+10t\le20P+10r.
$$

## Two periods with a large remainder

Suppose $p<2r$. For each diagonal projection count the field **pairs of blocks** with total load at most four. Pick a repeated projection maximizing this count $J$, and use reflection so that it is the difference. Write $J'$ for the opposite count, zero for an injective projection. We have $J'\le J$.

Singleton blocks have load at most four as above. Every pair has load at most six from at most three physical levels. Hence
$$
                 M\le3N+t\le N+2P\le3P.
$$
This proves the last two-period row if $3r\ge2p$. Assume $3r<2p$ from now on. Let $F$ count field difference pairs of total load six. Then
$$
                 2M\le5N+3t+2F-2J. \tag{4}
$$

Such a full pair occupies $d-2p,d,d+2p$ with two sites each and $|d|<r$. One block contributes at most two sites on the two outer levels combined. In detail, the upper outer level exceeds $p$, so $i-j\ge1$. The lower level requires $i-j\le-1$. If both occur in the same block they force the two opposite corners since the index differences are four apart. On just one outer level the index difference is nonzero, allowing at most two positions. Each block in a full pair must therefore contribute exactly two outer sites.

* With even index parity the block uses $(0,2),(2,0)$, so $a,b<r$. The shared sum $2p+a+b$ is saturated, of one parity, allowing at most $r$ such blocks.
* With odd index parity the two sites lie on one outer level. Their positions are $(1,0),(2,1)$ or the transposes. Again $a,b<r$, and $|a-b|\ge p-r+1$. Hence $s=a+b$ lies in $[p-r+1,3r-p-3]$. All such sums have one parity, giving at most $2r-p$ possibilities. Each block uses the two physical sums $s+p,s+3p$. These are the only levels of that field sum and parity, since $s-p<0$ and $s+5p>2n-2$ by $3r<2p$. A second block with the same $s$ gives a field sum pair of total load at most four. Each such repetition consumes a distinct member of $J'$.

It follows that $2F\le r+(2r-p)+J'$. Using (1), (4) and $J'\le J$ gives
$$
 M\le3P-N/2+(3r-p)/2.
$$
Twice this inequality plus $M\le N+2P$ gives $3M\le7p+3r+16$. Since $p<2r$, we obtain $15M\le17n+80$.

## Formal scope

The [Lean replay](../lean/replay.txt) includes the following parts.

* [ArcTolls](../lean/ArcTolls.lean) checks the entire finite price table, pair accounting and the two-period numerical implications.
* [ArcDoubles](../lean/ArcDoubles.lean) proves both cubic inequalities from two disjoint finite sets in an $r$ by $r$ square with the stated parity, capacity, cardinality and injectivity conditions.
* [ArcShortCounts](../lean/ArcShortCounts.lean) proves the one-period inequalities from the square and the partner estimates.

The translation from the original grid to these hypotheses is the paper proof above. In particular the classifications of partners and of the blocks contributing to $F$ are outside Lean. The existing formal [tangent calculation](../lean/ArcTangents.lean) is an ingredient. The table at the top is not an end-to-end formal theorem.
