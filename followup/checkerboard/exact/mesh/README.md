# When do uniform triangles suffice?

[Seven-page proof with diagrams](Mesh.pdf) · [Verification log](checks.txt) · [Original 120-term construction](../README.md) · [Formal uniqueness on that list](../rank) · [Segment construction](../projections.md)

*16 December 2026. A proposed computer-assisted proof for independent review. OpenAI Codex developed the mathematics, text and code in a user-directed investigation.*

## What was forced by the geometry?

Take the [quadratic part](../projections.md) of the checkerboard projection problem. Let $w^3-24w+14=0$ with $4<w<5$, and set $b=(w-4)/6$, $a=2b^2+3b+1/3$, $q=2+2b-a$. We want $T,V$ uniform on $[0,1]$ with the **sum** of the two diagonal laws equal to length on $[-a,-b]\cup[b,q]$. Neither diagonal law is prescribed separately.

In the unit square keep $b\le T+V\le q$ and either $-a\le T-V\le-b$ or $b\le T-V\le q$. Cut these polygons by the lines $T=i/n$ and $V=i/n$ for $i=0,\ldots,n$. Take all intersections inside or on a polygon, including its original corners. Any three noncollinear vertices of this arrangement **in the same polygon** can be joined. Triangles may overlap and cross many cells. A mark at $p$ means the density $3\beta_p$ relative to uniform area probability, where $\beta_p$ is the barycentric coordinate at $p$. The three marks generate all nonnegative affine densities. Their average is uniform.

| Allowed building blocks | Exactly the feasible grid orders |
| --- | --- |
| Nonnegative affine densities on triangles | $n\ge5$ |
| Uniform area on triangles | $n\ge6$ |

In the second row, **at most 50 uniform triangles** suffice for every $n\ge6$. This is a constructive upper bound. Here $n$ measures the spacing of lines in the auxiliary square. The result concerns the specified triangle search, independently of finite checkerboard size. It leaves [Prellberg's integer all-slopes conjecture](https://arxiv.org/pdf/2605.09215v2#page=9) open.

## Why the original list works, and why other lists work

At an interior extreme coordinate of one polygon that is absent from the other, all terms touching that level project to one side. Their combined density has to agree locally with one polynomial because every other density and the target do. The polynomial is zero on the opposite side and hence on both. Nonnegativity therefore rules out every term touching the extreme level. Repeat this test.

On the fifths grid this deletes six vertices and 3,888 of 12,120 marks. The 8,232 remaining marks **can all have positive weight simultaneously**. Their rank is 130 and the feasible weight polytope has dimension 8,102. The [original 120](../triangles.txt) on 107 geometric triangles form an irredundant vertex. Four moment identities reduce the dimension for their own knots and multiplicities to $31+33+60-4=120$. The full-rank test and the positive weights explain sufficiency after the search. We have no geometric rule selecting those particular columns in advance.

Two sharp numbers illustrate the distinction.

* Maximize the common component obtained by mixing all 8,232 marks with equal weights. Its mass lies strictly between 0.0753151862701 and 0.0753151862702. Thus every one of the surviving marks can carry at least this optimal mass divided by 8,232 in the same solution.
* Allow both marked terms and uniform area terms. The minimum total weight on the marked terms lies strictly between 0.0276596653681 and 0.0276596653682. A minimizer uses 58 marked and 66 uniform terms. This is a statement about a specific decomposition on the fifths grid.

The exact values are defined over the real cubic field by the two bases in [optima.dat](optima.dat) and the systems on page 5. Both primal and dual witnesses are reconstructed. For a second short proof excluding uniform terms alone, integer prices on 112 one-sided limits give 551 on the target and more than 581 on every surviving uniform triangle.

## Construct a measure or reproduce the proof

Run in this folder with Python 3.10 or later. Keep the adjacent files in the parent folder. All mathematical checks use only the standard library.

~~~sh
python -B -S example.py 37
python -B -S example.py 37 --table
python -B -S verify.py
~~~

The first command constructs and checks a solution for grid order 37. Replace 37 by any integer $n\ge6$. For $n=5$ the [original table](../triangles.txt) supplies the marked solution. The second command prints one row per **uniform** triangle. Each row gives the probability followed by $T_1,V_1,T_2,V_2,T_3,V_3$. Each field element $(x+yw+zw^2)/d$ occupies four integers $x,y,z,d$.

| File | What it checks |
| --- | --- |
| [catalogue.py](catalogue.py) | Clipping, deletions and counts. Orders 1, 2 and 4 fail by a missing endpoint. A price on strict upper tails excludes all 1,101 survivors for thirds. All 16,515 tail evaluations use two formulas. |
| [uniform5.py](uniform5.py) | Independent separation of all 2,744 surviving uniform triangles on fifths. |
| [extrema.py](extrema.py) | Two ways to compute every jump, exact recovery of the two optima, all primal equations and all 8,233 and 10,976 dual inequalities. |
| [moving.py](moving.py) | Nine fixed and four moving lists. Geometry, invertibility and positivity on 46 closed panels including the fixed cases. The proposed inverse uses floating point. Integer inequalities certify it. |
| [example.py](example.py) | Exact solution by projected densities and direct checks on every open knot span for the chosen parameter. The audit covers the fixed cases plus both ends and the midpoint of each range, 21 tests in all. |
| [verify.py](verify.py) | Runs all these checks, plus the parent folder's original slice, moment and rank checks. |

For the moving lists put $n=6k+j$, $0\le j<6$. Try $h=k/n$ in $[2/13,1/6]$ and then $h=(k+1)/n$ in $[10/59,7/41]$. The cuts on both axes are $h,2h,1-2h,1-h$. For $n\ge60$ the first choice always works. Each remaining order has a divisor in $\{7,8,9,10,11,15,17,23,29\}$ with a stored construction. The closed-panel proof includes irrational parameters. The audit in example.py is an additional check at individual points.

## Reading the data

The numbering restarts at zero in each catalogue. Within each polygon sort the points lexicographically after deletion. Put the negative polygon first. For [grids.dat](grids.dat) a header gives the type, reference denominator $d$ and indices $i,r$ for cuts $i/d,r/d,1-r/d,1-i/d$. A range header adds both endpoints and the panel count. The following line lists triples. Use the reference point labels throughout the range. At $1/6$ two projected levels of different triangles coincide. We retain the separate limiting jump equations and also check the actual density after merging.

For [optima.dat](optima.dat) use the full fifths grid. Enumerate three-element subsets in lexicographic order within each polygon, skip collinear triples and try each of the three marks in order. The first basis appends at index 8232 the equal average of all marks. The second basis instead appends the 2,744 uniform triangles in the corresponding order. The optima use the selected columns in these two dictionaries.

The 19-column test at the end of catalogue.py is an additional geometric check. Compared with the original list there are ten extra pole coordinates. The test constructs both signs of seven coordinate directions modulo preceding ones. In the remaining plane of coordinates 2 and 7, two positive first components have slopes straddling that of a negative first component, so the three rays generate the plane. Both signs of coordinate 5 then finish the argument. This gives another proof of simultaneous positivity. Start with unit weights on all survivors and use these 19 columns to cancel the ten extra coordinates with nonnegative additions. The result lies in the span of the original basis. Add a sufficiently small multiple of the resulting positive vector and subtract its coordinates on that basis. The original 120 weights stay positive.

To regenerate the optional drawings run `python draw.py` with ReportLab installed, then compile [Mesh.tex](Mesh.tex) with Tectonic. The new grid theorem and optimization checks are separate from the Lean developments for the [original LP](../../lean), the [120 fixed terms](../rank), the [21-segment proof](../lines) and the [general two-interval criterion](../pairs/lean).
