# Short windows by two bounds per profile

This proves the injective-axis case of [(1)](ordinary.md) for $q=1,\ldots,5$. It reconstructs the $8/5$ estimate from [kiro_conic, §§5.1–5.3](https://rstation.ai/problems/no_three_in_line/papers/5) using a single choice of charges for all five quotients. It is a finite argument with [C++ source](small.cpp). The long-window proof has no dependency on this computation.

For one occupied residue the index rectangle is $u$ by $v$, where $u,v\in\{q,q+1\}$. Put $h=u+v-2q$ and $k=u+v-1$. For a chosen subset of that rectangle write $x,y$ for its two **profiles**, the lists of selected counts on
$$
 i+j=0,\ldots,k-1,\qquad i+(v-1-j)=0,\ldots,k-1 .
$$
Each digit is in $\{0,1,2\}$, and each profile sums to the size $\ell$ of the selection. Swapping the axes reverses the second profile and preserves the first. Reflection of the second coordinate swaps the profiles, and a half-turn reverses both. We use either orientation of a nonsquare rectangle since our prices on a list and its reversal are equal. The initialization is constant. In the recursion the partner relation is invariant under reversing both lists, because the new shift is $-\delta-(h'-h)$. The simultaneous update that uses all subsets preserves reversal by the half-turn. This makes the axis swap harmless. The code checks both symmetries of the prices under reversal.

## Shifts

Reflecting the entire square by $j\mapsto n-1-j$ preserves long and short residue types. It carries difference groups to sum groups and reverses the local row index in each block. It therefore suffices to analyze the sums. Let the first block have residue coordinates $a,b$ and the second $a',b'$. The partner profile begins $\delta=(a'+b'-a-b)/p$ steps later. Necessarily
$$
 \delta\in\{-1,0,1\},\quad |2\delta+h'-h|\le2,\quad
 |h'-h|=2\Longrightarrow \delta\ne0 .
$$
For example, if $\delta=1$, both coordinates strictly increase, so neither dimension can increase. If $h'-h=2$, both coordinates strictly decrease. The opposite assertions follow by interchange. For each retained shift profiles are compatible if $x_{j+\delta}+x'_j\le2$ throughout the overlap. We may include shifts not realized by any residues.

## Inequalities

The checker constructs integers $L(x),U(x)$ for each list and type, both at most $2q$. It verifies
$$
 L(x)+U(y),\ U(x)+L(y)\ \ge\ 5\ell-4(u+v)
$$
for each selection with four-direction capacities. For every compatible pair $x,x'$ it enforces $U(x)+L(x')\le0$ and the reverse. Hence $g(x)=(L(x)+U(x))/2$ has
$$
 5\ell\le 4(u+v)+g(x)+g(y),\qquad
 g(x)+g(x')\le0 .
$$
Summing, the pairs have nonpositive contribution and the singletons contribute at most $2q(t_++t_-)\le8q(p-N)$. Since $\sum(u+v)\le2qN+2r$, this gives $5|S|\le8(qp+r)$.

The computation stores a profile as a base-three integer with the lowest level at the units digit. Each recursive branch adds one site in increasing index order, skipping exactly additions that would create a line count of three. The empty subset is included. For each first list and shift, the allowable partner lists are all lists bounded by the complementary digit caps. Computing prefix maxima one digit at a time gives the maximum $L$ over this entire set. Taking the minimum of its negative and $2q$ over shifts and partner types gives $U$. The search increases $L$ to correct lower inequalities. Its convergence mechanism is immaterial because all final inequalities are checked.

From the repository root, with any C++17 compiler, run for example

~~~sh
clang++ -O3 -std=c++17 -ftrapv followup/arcs/small.cpp -o small
./small
~~~

[Recorded output](small.txt). Counts include the empty placement once per type and only one rectangle orientation. There is no graph file, solver, floating point arithmetic or precomputed input.
