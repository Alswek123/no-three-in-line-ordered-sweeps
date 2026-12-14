# A bounded optimal density in every lattice direction

Research draft, 14 December 2026. OpenAI Codex, user-directed research. The certificate and the arguments here are subject to external review. [Finite consequences](finite-rate.md) · [Earlier spherical construction](README.md) · [Formalized four-direction LP](../lean/README.md)

## Statement

There is a nonnegative bounded density $f$ on the unit square of total mass $\alpha$, the [middle cubic root](../exact/README.md). It is a sum of 1,400 affine densities supported on triangles. For a primitive integer normal $(a,b)$ put

$$
 A=\max(|a|,|b|),\qquad C=1+((a+b)\bmod 2).
$$

The pushforward by $aU+bV$ has density at most $C$. For **every direction beyond the two axes and two diagonals** its density is at most $0.999281 C$. For all real $t\in[0,1]$ the projection by $U+tV$ has density below $15$. All statements about densities are almost everywhere. Reflection in either midline and interchange of coordinates preserve $f$.

The mass is optimal even if only the four basic projections are tested, by the continuous dual bound of [Prellberg, Section 4](https://arxiv.org/pdf/2605.09215v2#page=10). In [the Lean proof](../lean/Full.lean), the change $u=2U-1,v=2V-1$ gives four projection caps of one, exactly the normalization used in the square cover.

The following extra properties are useful on a finite grid.

* Let $g$ be the [parameter of the four-price cover](../exact/README.md#3-parameters-and-the-split). The axial projection density equals 2 on the outer intervals $[0,g/2]$ and $[1-g/2,1]$. It is at most $1.422$ on the open interval between them.
* Each of the two outer strips in the first coordinate contains an open rectangle where the second coordinate lies strictly in the central interval and $f$ is bounded below by a positive constant. The assertion also holds with the roles reversed.
* The support misses a fixed neighbourhood of each corner.
* The density extended by zero has bounded variation on every straight line, with one common bound. Indeed the restriction of each summand to its interval of support is affine, with at most two jumps and uniformly bounded height. Choose values on edges using the closed triangles.

## Construction

Keep the parameters $p,m,h$ from [the exact construction](../exact/README.md). Throughout, a marked triangle of mass $M$ means $3M\beta_0$ times uniform probability on that triangle, where $\beta_0$ is the barycentric coordinate of its marked vertex. The first of the three vertices is marked.

1. Read the 133 triangles and masses in [wide.txt](wide.txt). Multiply each mass by $m$ and transform its vertices by $(T,V)\mapsto (x,y)=(p+mT,mV)$.
2. Use the following table for the remaining mass $h$. Divide the vertex coordinates by 2 to obtain $(R,S)$. Take the orbit under simultaneous negation and interchange of the two coordinates. Keep the mark and ignore the order of the two unmarked vertices. Split the mass $h w/114$ equally over the distinct orbit elements. The first ten orbits have size four and the last has size two. Transform each vertex by $x=(1+p)/2+hR,\ y=(1-p)/2-hS$.

| $w$ | Mark | Second | Third |
| ---: | --- | --- | --- |
| 12 | $(-2,1)$ | $(-2,2)$ | $(-1,1)$ |
| 8 | $(-2,1)$ | $(-1,0)$ | $(-1,1)$ |
| 26 | $(-2,2)$ | $(-2,1)$ | $(-1,1)$ |
| 16 | $(-1,0)$ | $(-2,1)$ | $(-1,1)$ |
| 17 | $(-1,0)$ | $(-1,1)$ | $(0,0)$ |
| 14 | $(-1,0)$ | $(0,-1)$ | $(0,0)$ |
| 4 | $(-1,1)$ | $(-2,1)$ | $(-2,2)$ |
| 6 | $(-1,1)$ | $(-2,1)$ | $(-1,0)$ |
| 7 | $(-1,1)$ | $(-1,0)$ | $(0,0)$ |
| 1 | $(0,0)$ | $(-1,0)$ | $(-1,1)$ |
| 3 | $(0,0)$ | $(-1,0)$ | $(0,-1)$ |

For every resulting triangle of mass $M$, take the image

$$
 (U,V)=\big((x+y)/2,(x-y)/2\big)
$$

and all its images under the eight symmetries of the square, including the identity once. Assign mass $M/2$ to each, retaining multiplicities. This gives mass $4(m+h)=\alpha$. No sorting of $R,S$ is needed. For the second part, $|R+S|\le1/2$ and $|R-S|\le2$ on every triangle. Thus $U$ lies in $[1/2-h,1/2+h]$, strictly inside the central interval, and $V$ in $[(p-h/2)/2,(p+h/2)/2]$, strictly inside an outer interval. Every such triangle has positive density in its interior. Symmetry gives the promised rectangles. Every vertex in centred coordinates $(u,v)=(U-1/2,V-1/2)$ satisfies $|u|+|v|\le 1-p/2$.

The table arose by subdividing the strip $|R+S|\le1/2$ in the square $[-1,1]^2$ with mesh $1/2$. Use the diagonal of constant sum in each cell. Matching the uniform marginals and the sum projection left four free parameters. We tested the extra directions and searched for a small common denominator. This search is unnecessary to verify the result.

## Checking the infinite list of directions

Run **python -B -S solid.py** from this directory. The program checks the expanded triangles directly. See [captured output](../verification/solid.txt). All arithmetic uses the ordered cubic field or outward integer bounds. The code computes an upper bound of $8117$ for the density by summing $6M/|\det|$ over the triangles, with determinant taken on the two edge vectors of each triangle. The estimate is deliberately loose.

**Basic and small normals.** Take any one-dimensional projection. For one triangle let its three projected knots be $l\le r\le s$. The density on a nonempty span $l<t<r$ is

$$
 \frac{3M}{s-l}
 \begin{cases}
 X(2-X-Y)&\text{mark at }l,\\
 X^2&\text{mark at }r,\\
 XY&\text{mark at }s,
 \end{cases}
 \qquad X=\frac{t-l}{r-l},\quad Y=\frac{t-l}{s-l}.
$$

Use the reflected formula on the other span. This follows by slicing a triangle parallel to its level lines, as in [the earlier proof](../exact/README.md). It also covers repeated knots by ignoring zero-length spans. Nondegeneracy excludes atoms. Each factor in the cases lies between zero and one.

[The exact polynomial sweep](sweep.py) adds the coefficients at the beginning of a span and subtracts them at its end. Check both one-sided endpoints and any interior maximum of the resulting quadratic between consecutive knots. The final coefficients vanish. The new [solid.py](solid.py) passes only triangles to this calculation. It splits the axial sweep at both ends of the central interval and checks equality of all three coefficients with those of the constant 2 on each outer span. The full axial and diagonal peaks are 2 and 1, respectively. The axial central peak is bounded by $1421052632/10^9$.

**Large normals.** Normalize by symmetry to $(1,t)$, $0\le t\le1$. Use 96 equal closed slope intervals. The projection of each vertex is affine in $t$, so outward bounds at the endpoints give bounds $[L_i,H_i]$ on the whole interval. At every slope the triangle projects inside $[\min L_i,\max H_i]$, and its span is at least $\max L_i-\min H_i>0$. Over that entire interval of offsets charge $3M$ divided by this last lower bound. Scan the interval endpoints in increasing order, adding before subtracting at ties. [The arithmetic](universal.py) brackets the defining root with denominator $10^{60}$ and rounds outward on the grid $10^{-13}$. The largest sum over the 96 scans is bounded by $14.6984196562390$. This proves the claim for all real slopes and gives a bound below $15/A$ on the lattice projection.

If $AC\ge16$ this last bound is below $15C/16$. For $AC<16$, symmetry leaves 35 extra primitive normals $a>b>0$. The exact sweep checks 11,679 nonempty spans and bounds the largest fraction of capacity by $999280122/10^9$, at $(3,1)$. This proves the uniform strict margin. A second calculation in [crosscheck.py](crosscheck.py) takes the same orbit data, checks the three uniform local projections by direct slicing and uses interval subdivision on 4,272 subintervals for the 35 normals. It uses [the earlier directed arithmetic](universal.py) with the sphere entries removed and obtains the slightly looser bound $0.9995 C$. The two methods share input and field arithmetic. The triangle calculations and the finite-grid refinement are separate from the Lean formalization of the four-direction LP limits.
