# Geometry and counting for the remaining triples

*Proposed proof, 15 December 2026. OpenAI Codex, user-directed research. No Lean verification.*

Write $h(xy)$ for the maximum absolute coordinate of the primitive integer direction through distinct sites $x,y$. Let $L=\log n$. Suppose a random subset $U$ of an $n$ by $n$ square satisfies two conditions for $C_0\ge1$ and a parameter $K\ge L^2$.

1. Every line of height at most $\sqrt L$ contains at most two selected sites.
2. For any $k\le K$ specified sites, the probability they are all selected is at most $(C_0/n)^k$.

The [inclusion estimates](sampling.md) provide (2). We require no lower bounds or independence.

## Extraction lemma

Fix $s\ge5$, $\epsilon>0$, and $0<\gamma<1$. By deleting $o(n)$ sites in expectation, one obtains a set with the following properties. All are preserved under further deletions.

* No four sites lie on a line. Form the 3-uniform hypergraph whose vertices are the surviving sites and whose edges are their collinear triples. Its maximum degree is at most $C_1 L$ for a constant depending only on $C_0$.
* Its Berge girth is greater than $g=\lfloor(1-\gamma)L/\log L\rfloor$. A Berge cycle has distinct edges and distinct junction vertices, one at each consecutive pair of edges, cyclically. Its length is the number of edges.
* Every subset of $k$ vertices, for $1\le k\le \min(K,n/L^{s+\epsilon})$, spans **strictly fewer** than $s k/(2s-1)$ edges.
* Every such subset admits a colouring with three colours in which each of its collinear triples uses all three colours. Consequently the union of any two colour classes contains no collinear triple.

In particular, the restrictions concern **all** small subsets of the same realization. They do not provide a common three-colouring on the whole board. Any fixed finite number of choices of $s,\epsilon$ may be handled together, by taking the union of the deletion lists.

## Degree and four points on a line

There are $O(b)$ directions of height $b$, each having $O(n/b)$ sites on the line through a given site. Above $\sqrt L$ the expected number of collinear quadruples is at most
$$
    O\!\left(n^2\sum_{b>\sqrt L} b(n/b)^3 n^{-4}\right)=o(n).
$$
Delete one point per quadruple. Any triple hypergraph now considered is linear, meaning that two distinct edges share at most one vertex.

The number of possible triples at a fixed vertex is at most $C_2 n^2\log n$ by the same summation with exponent two. For $t=\lceil C_1\log n\rceil$, the other vertices of $t$ surviving edges through a vertex are all distinct. The expected number of such stars is at most
$$
        C_0 n\frac{(C_2 C_0^2\log n)^t}{t!}=o(1)
$$
for sufficiently large $C_1$. Delete their centres. Every upper estimate can use (2) on the original random set since deletions only lower inclusion probabilities.

## Closing a cycle

Use the [two-edge path estimate](junctions.md). Its first part gives
$$
       T(x,y)=\sum_{z\notin xy}\frac1{h(xz)h(yz)}\le n^{o(1)}
$$
uniformly for distinct $x,y$. Its second part will be used in the configuration count.

A shortest Berge cycle in a linear 3-uniform hypergraph is loose. Its nonconsecutive edges are disjoint, since an extra intersection would shorten the cycle, and its consecutive edges meet only at their indicated vertices. Thus a shortest cycle of length $j\ge3$ uses $2j$ vertices. Count all loose cycles of lengths $3\le j\le g$. Open one at a junction, choose its first point in at most $n^2$ ways, and grow the first $j-2$ edges as a path in at most $(C_3 n^2\log n)^{j-2}$ ways, including the choices of junctions.

For the last two edges let $x,y$ be the two ends already specified and $z$ their new common junction. The case $z\in xy$ would give four collinear sites. Choosing the two free vertices and summing over $z$ costs at most $n^{2+o(1)}$ by the bound on $T(x,y)$. The resulting expectation, including (2), is at most
$$
 \sum_{j=3}^{g} n^2(C_3 n^2\log n)^{j-2}n^{2+o(1)}
                       (C_0/n)^{2j}\le n^{1-\gamma+o(1)}.
$$
Delete a point from each counted cycle. A remaining shortest cycle of length at most $g$ would have been one of these loose cycles.

## A reduction for sparse triple systems

Call a triple system **thin** if $9|F|<5|\bigcup F|$ for every nonempty subfamily $F$. Call a vertex private if it belongs to exactly one edge. Each nonempty thin system offers one of the following reductions.

1. Remove one edge with at least two private vertices.
2. Remove two edges meeting at a vertex $z$ of degree two, each having a private vertex.

To see this, assume the first option is unavailable. Let $W$ be the set of vertices of degree at least two. For each edge $e$, $q_e=|e\cap W|$ is two or three. Charge each vertex in $e\cap W$ the number $q_e$. Since $q_e^2+5(3-q_e)=9$, the total charge is less than $5|W|$ by thinness. Some vertex receives at most four. It belongs to exactly two edges and each contributes exactly two. This proves the reduction, also formalized in [Ear.lean](lean/Ear.lean).

## Counting thin configurations

Choose $0<\zeta<\epsilon/3$. Delete one point from every disallowed two-edge path using the [second path estimate](junctions.md#pruning-the-paths). The expected cost is $o(n)$. Every remaining path must obey the deterministic restriction of that estimate. In particular, for any prescribed endpoints there are at most $C n^2 L^{2+\zeta}$ possible paths.

For a connected linear thin system with $k$ used vertices and $m$ edges put
$$
                           b=2m-k+1.
$$
This is the number of edges of its bipartite incidence graph beyond a spanning tree. We claim that, up to translation, the number of realizations with all paths allowed and no four points collinear is at most
$$
                 C^m n^{2m-2b} L^{m+\zeta b}.                 \tag{4}
$$
We count realizations of a fixed representative, with a fixed choice of reductions. Record each component with a chosen vertex at the origin. Keep only shapes that fit the board after translation, so every coordinate difference is at most $n$ in absolute value.

Here is an induction. A single ordered triple has $O(n^2 L)$ possible shapes by summing $O(a)(O(n/a))^2$ over heights $a\le n$. In this base case $b=0$. In any larger connected system the first reduction removes two private vertices, leaving a connected system with unchanged $b$. Reattaching the edge costs at most the same $O(n^2 L)$.

For the second reduction write the edges as $\{x,z,u\}$ and $\{y,z,v\}$ with $u,v$ private. Since the first option is unavailable, $x,y$ survive. They are distinct by linearity, and $z$ cannot lie on $xy$ by the four-point rule. Removing the two edges and the three vertices $u,v,z$ leaves one or two components, all thin.

* If the remainder is connected, its excess is $b-1$. With $x,y$ fixed, restoring the path costs at most $C n^2 L^{2+\zeta}$. This is exactly the allowance in (4).
* If there are two components, one contains $x$ and the other $y$. Their excesses add to $b$. Take any two ordered triple shapes, in at most $C^2 n^4 L^2$ ways. Identifying their copies of $z$ fixes the displacement from $x$ to $y$, hence the relative translation of the two old components. No further factor is needed.

Increasing $C$ if necessary proves (4). Each final shape has at most $n^2$ translations on the board. For $k\le K$, multiplying by the inclusion bound on the **original** random set gives the following expected number of surviving realizations of this type:
$$
         C^m C_0^k n^{1-b} L^{m+\zeta b}.                     \tag{5}
$$

## Summing the shapes

Set $s'=s+\epsilon/3$ and $\lambda'=s'/(2s'-1)$. Consider connected linear thin systems with $m\ge\lambda' k$. Then $b\ge k/(2s'-1)$ and $m\le s'b$. The number of their isomorphism types for fixed $k,m$ is at most
$$
                           C_{s'}^k k^b .                     \tag{6}
$$
Indeed take a rooted ordered spanning tree of the incidence graph with its two vertex types, on $k+m\le2k$ vertices. Encode it by the walk around it and the types using $O(k)$ bits. Number its vertices in traversal order. The remaining $b$ edges cost at most $\binom{(2k)^2}{b}\le(C_{s'} k)^b$ choices, and $b=O(k)$. Every type has such an encoding. For each type choose only one representative and one reduction sequence. No labelling or order factorial is needed.

Multiply (5) by (6). Since $k\le n/L^{s+\epsilon}$,
$$
 n\sum_{k,m} C_2^k (k/n)^b L^{m+\zeta b}
 \ \le\ n\sum_{k\ge1} k\left(C_2 L^{-\epsilon/(3(2s'-1))}\right)^k
 \ =\ o(n).
$$
Delete one site per such realization.

## Why this excludes every dense subset

Suppose a remaining subset of admissible size spans at least $\lambda=s/(2s-1)$ times its size in triples. Choose a minimal nonempty subfamily of these triples having $m\ge \lambda k$ on its $k$ used vertices. It is connected, since otherwise some component qualifies. Its incidence graph contains a cycle by $2m-k+1>0$, so $k>g$ tends to infinity. Every proper subfamily is thin by minimality and $\lambda\le5/9$.

Remove one edge. The remaining thin system has $m-1\ge \lambda k-1>\lambda' k$ for all large $n$. Its number of used vertices is at most $k$. Some connected component therefore meets the threshold in the preceding count. This is impossible. The one-edge removal here avoids assuming that the original violating family admits the reduction.

## Three colours locally

Form a graph on an allowed small subset $W$, joining two vertices whenever a collinear triple in $W$ contains them. We claim that every nonempty induced subgraph has a vertex of degree at most two. **Keep the edges of this graph fixed** when restricting to a smaller vertex set, even if the third site in a triple is removed.

Let $U$ be the nonempty vertex set of such a subgraph. Take the family $F$ of triples of $W$ meeting $U$ in at least two vertices. If it is empty the claim holds. Otherwise write $q_e=|e\cap U|$ and charge each $x\in e\cap U$ the number $q_e$. Since $q_e$ is two or three, we have
$$
                       q_e^2+5(3-q_e)=9 .
$$
The union of all the triples in $F$ has size at most $|U|+\sum_{e\in F}(3-q_e)$. Sparsity on this union gives $9|F|<5|\bigcup F|$ since $s/(2s-1)\le5/9$. It follows that the sum of charges on $U$ is less than $5|U|$. Pick a vertex charged at most four. Its number of neighbours is at most two, since $3(q_e-1)\le2q_e$ for both possible values of $q_e$.

Remove such vertices successively. Reinsert them in reverse order, each time choosing a colour avoiding the at most two neighbours already present. This works even with an arbitrary list of three allowed colours at each vertex. Taking the same three colours throughout gives the stated property. This proves the extraction lemma.

The ratio $5/9$ is sharp for the **low-degree vertex argument**. For example, take two disjoint triples and join corresponding points by three more triples, each with its own new vertex. The five triples use nine vertices. Every subfamily of $t$ triples uses at least $9t/5$ vertices. To see it, let $i$ count the first two triples and $j$ the joining triples. The union has size $3i+3j-ij$, and $6(i+j)\ge5ij$ for $0\le i\le2$, $0\le j\le3$. The subgraph induced on the six original points has minimum degree three. This example still admits a three-colouring.

See the [Lean statements and replay](lean/README.md) for the finite colouring implication, including the integer determinant version.
