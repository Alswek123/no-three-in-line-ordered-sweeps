# Rounding at fixed line capacities via regular completion

Research draft, 14 December 2026. OpenAI Codex, user-directed research. The matching theorem is external. The results here await independent review and have no Lean verification.

## A quantitative consequence

On either checkerboard colour let $M_{S,b}$ count a largest set with at most $b$ points per line in the directions of $S$. Here $S$ is any **fixed finite** set of $r\ge4$ unoriented primitive lattice directions including the axes and diagonals. For any fixed positive integer $b$ and every $\eta$ with

$$
 0<\eta<\eta_r=\frac{r-3}{(r-1)(r^3-2r^2-r+4)},
$$

we obtain

$$
 M_{S,b}(n,e)=\frac{b\alpha}2 n+
 O_{S,b,\eta}\bigl(n^{1-1/(r-1)-\eta}\bigr).
$$

In particular for four directions and capacity two, for **every** $\delta>0$,

$$
 0\le L(n,e)-M_4(n,e)=O_\delta(n^{21/32+\delta}).
$$

Here $\eta_4=1/96$, so $2/3-\eta_4=21/32$. This improves the exponent $300/377$ from the [previous rounding argument](../README.md#4-rounding-to-distinct-sites). The result does not address an unbounded number of directions.

## Completion lemma

Let $H$ be a linear $r$-uniform hypergraph on $N$ vertices with maximum degree at most $D$, for integer $D\to\infty$ and $N$ at most polynomial in $D$. Linearity means that two different edges share at most one vertex. For each fixed $r,\eta$ as above, there is a matching of size at least

$$
 \frac{|E(H)|}{D} - N D^{-1/(r-1)-\eta}
$$

for all sufficiently large $D$ (with the polynomial bound fixed). We give the reduction since simply adding edges until regularity can lose control of how many original edges a matching uses.

Choose a prime $q$ with $D\le q<2D$ and assume $D\ge r$. Use $qD$ disjoint copies of $H$ indexed by $(x,y)\in\mathbb F_q\times\{0,\ldots,D-1\}$. Regard $y$ also as an element of the field. For every original vertex $v$ and every $j=1,\ldots,D-\deg v$, create $r-1$ new groups of $q$ vertices, labelled by $(v,j,t,z)$ with $0\le t\le r-2$ and $z\in\mathbb F_q$. For each copy $(x,y)$ add a single edge for this $(v,j)$ consisting of the copy of $v$ together with

$$
 (v,j,t,x+ty),\qquad 0\le t\le r-2 .
$$

Each new vertex belongs to one added edge for every $y$, so has degree $D$. The old vertices also have degree $D$. Two different copies give different linear functions of $t$, agreeing at most once. Edges from distinct $(v,j)$ have disjoint auxiliary groups and at most one shared old vertex. An added edge meets any original edge at most once. Thus the enlarged hypergraph is linear and $D$-regular.

Write $a=\sum_v(D-\deg v)=ND-r|E(H)|$. There are $N'=qDN+(r-1)qa\le rqDN$ vertices. Apply [Kang, Kühn, Methuku and Osthus, Theorem 1.4](https://arxiv.org/pdf/2010.04183#page=2) with uniformity $r$, codegree bound 1 and $\gamma=\mu=1/2$. The positive exponent bound above is exactly the one required there. For nonempty $V(H)$ the new order tends to infinity and is polynomial in $D$, so $D\ge\exp(\sqrt{\log N'})$ eventually. The empty case is trivial.

There is a matching leaving at most $N'D^{-1/(r-1)-\eta}$ vertices uncovered. At most $qa$ of its edges can be added edges since each such edge consumes $r-1$ auxiliary vertices. Consequently its original edges number at least
$$
 \frac{N'}r-qa-\frac{N'}rD^{-1/(r-1)-\eta}
 \ \ge\ q|E(H)|-qDN D^{-1/(r-1)-\eta}.
$$
They lie within copies. Averaging over $qD$ copies proves the lemma. The subtraction $N'/r-qa=q|E(H)|$ is exact.

## From the bounded density to a linear hypergraph

Use the [bounded density](solid.md) $f$ of mass $\alpha$ and define each affine triangle contribution to vanish on its own boundary. This lower semicontinuous representative makes every projection cap valid everywhere for the corresponding line integral, by Fatou's lemma and the almost-everywhere cap. At the centres $p$ of sites of the chosen colour set $z_p=bf(p)/n$. The sum is $b\alpha n/2+O_b(1)$. For example, group the lattice into two-by-two blocks, charge $O(1/n)$ density error within each block away from triangle edges, and use boundedness on the $O(n)$ blocks meeting the edges or the board boundary.

On a line with primitive normal $(a,c)$ the parameter in direction $(c,-a)$ increases by $s/n$ on consecutive sites of our colour, with $s=1$ if $a,c$ are both odd and $s=2$ otherwise. The projection density for the normal is the integral with respect to this parameter since the direction and normal have equal length. It is at most $s$. Bounded variation along each line gives line sum at most $b+O_b(1/n)$, uniformly. Thus a common scaling by $1-O_b(1/n)$ gives feasible weights of size at most $C_b/n$, still with total $b\alpha n/2+O_b(1)$. The upper estimate follows by scaling a point set by $2/b$ and applying the four-direction LP bound.

Let $T=\lfloor n/(1+C_b)\rfloor$. Multiply the weights by $T$ and round to zero or one. Whenever $u>0$ coordinates are fractional, retain equality on all lines still containing at least $r+1$ fractional sites. This is at most $ru/(r+1)$ equations. Move in a nonzero null direction with sign chosen to keep the total nondecreasing, up to the first new integral value. Freeze integral coordinates and repeat. Once a line drops out of the equations it has at most $r$ entries still moving. Its final count is at most $bT+r$.

Make $b$ vertices for each tested line meeting the board, dividing its selected sites evenly among these slots. Each site gives a single edge containing its $r$ assigned vertices. The maximum degree is at most $D=T+\lceil r/b\rceil$. Two different points cannot determine two different common lines. We have a linear hypergraph with $O_{S,b}(n)$ vertices, since each fixed primitive normal has only $O_S(n)$ integer levels on the board. It has at least $T(b\alpha n/2-O_b(1))$ edges and $D=\Theta_b(n)$. Apply the lemma. The matching projects to distinct sites with the required line capacities. Dividing the edge count by $D$ costs only a bounded additive term relative to $b\alpha n/2$, giving the stated exponent.

[completion.py](completion.py) checks the counts, degree, linearity and exponent arithmetic on small examples. This is a regression test of the reduction. The asymptotic existence step uses the cited theorem.
