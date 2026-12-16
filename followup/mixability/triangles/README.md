# Uniform projections from eight triangles

[Eight-page note with figures](Triangles.pdf) · [Exact checks](checks.txt) · [Original projection problem](../../checkerboard/exact/projections.md)

*16 December 2026. OpenAI Codex developed the mathematics, text, figures and code in a user-directed investigation. The results are offered for independent review.*

## The simple rule

Write $U_a$ for the uniform law on $[-a,a]$. For strictly positive half-widths $a,b,c$ satisfying strict triangle inequalities, choose uniform area on **at most eight triangles** to achieve $X\sim U_a$, $Y\sim U_b$, $-X-Y\sim U_c$. Use only the vertices of the hexagon cut from $x+y+z=0$ by the three intervals. The density is bounded above and bounded away from zero on the whole hexagon, up to null sets.

Take a triangle and its negative in equal shares. In each projection, there is now at most one positive interior knot and no jump. Total mass and one endpoint height determine whether the whole density is uniform. Only full boundary edges contribute to the endpoint heights. The table on **page 2** gives the resulting three equations and both branches of the closed formula. The interval feasibility criterion itself is known, see [Wang and Wang, Theorem 3.1](https://sas.uwaterloo.ca/~wang/papers/2015Wang-Wang-MOR.pdf#page=10).

In the dictionary of twenty uniform triangles on these vertices the worst-case minimum is eight, attained at $(10,9,2)$. It is seven for $(2,2,1)$. These lower bounds are obtained by exact enumeration. Page 7 extends the positive-density construction to sections of boxes in all dimensions under strict polygon inequalities.

## The checkerboard instance

Page 3 treats the **linear** part of the folded dual. The first three vertices in $(X,Y)$ are $(1,-1),(1,-1/2),(-1/2,1)$. The last three are their negatives in the same order. Label them from 0 to 5. Split each row's mass equally between the indicated triangles.

| Triangles | Total probability |
| --- | --- |
| 012 and 345 | $1/4$ |
| 015 and 234 | $1/6$ |
| 024 and 135 | $1/3$ |
| 045 and 123 | $1/4$ |

The fourth projection only has to respect a capacity bound. The density of $|X-Y|$ equals $74/147$ on $(0,3/2)$ and $(96/49)(2-u)$ on $(3/2,2)$. Its essential supremum is $48/49$. This part can therefore be done with uniform planar triangles. The [120 marked terms](../../checkerboard/exact/rank) and the [grid theorem](../../checkerboard/exact/mesh) address the separate **quadratic** part, in which the two diagonal measures are pooled.

## Matching the fourth projection exactly

Prescribe $X,Y\sim U_1$, $X+Y\sim U_t$ and $X-Y\sim U_s$ with $t,s>0$. The second moment forces $t^2+s^2=4$. For every such pair, **at most 28 uniform triangles** suffice. Using only vertices of the eight-sided support polygon works **exactly when $ts\ge1$**, and then 20 suffice. The smaller products use four extra points, given explicitly on page 6.

The [spherical construction](../../checkerboard/exact/Projections.pdf) gives $t=1/2$, $s=\sqrt{15}/2$. This falls just below the threshold. The 28-term alternative matches all four of those laws, while the eight-term construction above suffices for the actual LP.

## Reproduce or generate an example

Use Python 3.10 or later with assertions enabled. No third-party packages are needed for the mathematics.

~~~sh
python -B -S verify.py
python -B -S example.py 1/2
python -B -S example.py 6/5
~~~

* [triangles.py](triangles.py) implements the formula and checks densities by exact slices. For any strict triple of rational half-widths call `weights(a,b,c)` and `vertices(a,b,c)` with integer or `Fraction` inputs.
* [minimum.py](minimum.py) checks the support lower bounds by exact elimination.
* [octagon.py](octagon.py) checks polynomial signs and a continuum of moment identities. The degree bound, interpolation argument and passage from moments to measures are on page 6.
* [example.py](example.py) takes a rational $0<t<2$ and prints the central checkerboard solution followed by the four uniform laws with half-widths $1,1,t,\sqrt{4-t^2}$. It also checks all four densities exactly using rational or quadratic arithmetic. In the second list the coordinates are $(S,D)$ and labels run from 0 through B.

To build the PDF run [figures.py](figures.py) with ReportLab installed, then compile [Triangles.tex](Triangles.tex) with Tectonic. The proofs here are separate from the [Lean results for the original fractional LP](../../checkerboard/lean).
