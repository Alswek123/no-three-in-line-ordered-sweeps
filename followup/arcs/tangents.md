# The tangent bound used in both arguments

[Short and long windows](ordinary.md) · [One checkerboard colour](mono.md)

An arc in the projective plane over an odd prime field meets every line in at most two points. A line meeting it in two points is a secant, one meeting it in exactly one point a tangent. Let the arc have size $k$. We will use the following form of Segre's tangent bound.

**Lemma.** If $X$ is outside the arc and lies on a secant, then at most $2(p+2-k)$ tangents pass through $X$.

See [Hirschfeld's survey, Theorem 5.2](https://www1.mat.uniroma1.it/ricerca/rendiconti/ARCHIVIO/2006%281%29/13-28.pdf#page=10) and [kiro_conic, Lemma 3](https://rstation.ai/problems/no_three_in_line/papers/5). We include the argument to specify the hypotheses and avoid exceptions at small $k$.

## Proof

The $p+1$ lines through any arc point show $k\le p+2$. At equality all these lines are secants, so the $p+2$ arc points would split into pairs on lines through any external point, impossible by parity. Thus $k\le p+1$. A line disjoint from the arc exists since the number of such lines is
$$
 p^2+p+1-k(p+1)+\binom{k}{2}>0.
$$
Use this line at infinity to write the arc as $(x_i,y_i)$ in affine coordinates. This choice is local to the proof. Dual coordinates $[u:v:w]$ stand for lines $ux+vy+w=0$.

On the dual line $L_i$ given by $w=-x_i u-y_i v$, form the binary homogeneous polynomial
$$
 f_i(u,v)=
 \frac{u^p v-uv^p}{\prod_{j\ne i}((x_j-x_i)u+(y_j-y_i)v)} .
$$
The numerator splits into the $p+1$ distinct linear factors of the projective directions up to a unit. The denominator removes $k-1$ distinct factors by the arc property. The remaining degree is $p+2-k$, and the zeros are precisely the tangents at $i$.

At $L_i\cap L_j$, the two cancelled factors for the secant $ij$ are negatives. All other denominator factors agree there. Thus $f_i=-f_j\ne0$ there, using the same vector representative of the intersection. Consequently the squares are compatible.

These squares are restrictions of a homogeneous ternary polynomial $G$ of degree $d=2(p+2-k)$. Indeed, extend the first square and add the lines one at a time. On the next line the discrepancy vanishes at the distinct intersections with all previous lines. If their number exceeds $d$, the discrepancy vanishes identically. Otherwise it is divisible by the restrictions of the product of the previous line equations. Extend the homogeneous quotient off that line and add the product times the extension. This preserves all earlier restrictions.

Finally the pencil of lines through $X$ is a dual line. A secant gives a nonzero value of $G$ on it. The restriction therefore has at most $d$ distinct projective roots and includes all the tangents through $X$ among its roots. This proves the lemma.

## Two uses at infinity

Write $N$ for the size of an affine arc. For any of $x,y,x+y,x-y$, group the arc points by the value of the form over the field. There are pairs and singletons. If a pair occurs then the lemma bounds the number of singletons by $2(p+2-N)$. In that direction the number of occupied values is at most
$$
 h\le\min\{N-1,p+2-N/2\}\le(2p+3)/3. \tag{1}
$$

If the $x$ and $y$ projections are both injective, adjoin their two points at infinity to the arc. The new set is still an arc, has $N+2$ points and has the line at infinity as a secant. For **each** diagonal projection its point at infinity lies on this secant, and the original diagonal singletons are still tangents. Thus
$$
 N\le p-1,\qquad t_+,t_-\le2(p-N). \tag{2}
$$
This applies even when the original diagonal projection is injective.
