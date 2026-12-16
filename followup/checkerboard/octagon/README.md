# Two equivalent boards for checkerboard Conjecture 2

**16 December 2026** · [Octagon reduction](Octagon.pdf) · [Sixteen polygons and a finite obstruction](Polygons.pdf) · [中文说明](zh.md) · [Formal statement](lean/Octagon.lean) · [Source problem](https://arxiv.org/pdf/2605.09215v2#page=9)

On a board of side $n$, let $D(n)$ be the maximum size of a set whose points have the same coordinate-sum parity and which has at most two points on every line. Write $\alpha=1.5768233968738\ldots$ for the middle root of $401X^3-1744X^2+2240X-768$.

Define $O(m)$ by allowing both colours on an $m$ by $m$ board with rows and columns indexed from zero, keeping only the sites

$$
   |u-(m-1)/2|+|v-(m-1)/2|\le m/\alpha .
$$

The no-three condition still uses **all** directions. The result is

$$
    D(n)/n\to\alpha\quad\Longleftrightarrow\quad O(m)/m\to 2 .
$$

The corresponding statements for the upper limits are also equivalent. A proof of the full checkerboard limit would imply the limit $2$ for ordinary unrestricted squares and the same $\alpha$ for either prescribed colour. We have no construction attaining the proposed limits. The reduction leaves Conjecture 2 open.

## Sixteen polygons suffice

The [second note](Polygons.pdf) replaces the entire octagon by a fixed collection of 16 polygons of total area fraction $0.25431003250519\ldots$ in the full square. Write $M(m)$ for the maximum on this smaller board. The equivalences above hold with $M$ in place of $O$, including the one for upper limits. In fact any legal octagon set $T$ can be restricted to the polygons by deleting at most

$432+\sqrt{768000m(2m-|T|+4)}$

points. On the original single-colour board one can also remove vanishing strips around the price transitions. These are stability statements for arbitrary inputs.

For **every $m\ge3$**, even fractional weights on the polygons under just the four basic capacities have total strictly below $2m$. Thus $M(m)\le2m-1$. The proof uses the absolute first moment of the two diagonal projections as well as their second moment. A discrete variance bound forces a consecutive run of unit weights, whose odd length would have to divide $16$.

At $m=18$, all 76 available cells can be covered by fourteen lines. The [28 points](eighteen.txt) meet every one of the 16 pieces and have no collinear triple. Thus $M(18)=28$. The larger octagon at the same size admits 35 points. The finite problems are genuinely different.

~~~sh
python -B mask.py --example --scan 10000
python -B mask.py --width 18 --check eighteen.txt
python -B mask.py --width 47 --csv > available.csv
python -B shape.py
~~~

The membership test in [mask.py](mask.py) uses rational bracketing and refinement. In the positive root parameter the two functions $h/\alpha,1/\alpha$ decrease. Every cut used is a rational affine expression in one of these or in their sum. The cubic is irreducible modulo 5 and the two coefficients of the linear and quadratic terms in the numerators of $\alpha,h$ have determinant 9624 up to sign. Hence $1,h/\alpha,1/\alpha$ are rationally independent. No tested boundary at positive width lies exactly on the grid. The scan illustrates the proof and is unnecessary for the universal theorem.

## How the reduction works

* The change from $(x,y)$ to half the sum and half the difference preserves collinearity and puts a single colour on an ordinary integer lattice, up to translation.
* The four-family price estimate bounds the total distance of selected points outside a central square in the new coordinates. A weighted count of unfilled inner levels controls what happens at the boundary. With $m=\lfloor n\alpha/2\rfloor+1$ one obtains

$$
 .2375\,\max(0,2m-O(m)-8)^2\le n(\alpha n-D(n))+2.65 .
$$

* For the maximum $F(m)$ on the ordinary square the constant $8$ becomes $6$. Bounds at several nearby widths can be combined. If $F(m)\le (2-\eta)m$ eventually with $0<\eta\le1$, then $\limsup D(n)/n\le\alpha-2(1.46-1.26t)t^2$ for $t=\eta\alpha/4$. This is a conditional implication.
* In the other direction $O(m)\le D(2\lfloor m/\alpha\rfloor+1)$. Rounding can force at least one empty slot. Exact filling at all widths is too much to ask.

## Formal verification

[OctagonBoard](lean/OctagonBoard.lean) defines the finite sets and the precise conjecture, using [Integral](../lean/Integral.lean) for the underlying collinearity predicate. The first set of theorems uses **CheckSquare**, the second **ContactBoard** and **NoFill**.

| File | What to check |
| --- | --- |
| [Octagon](lean/Octagon.lean) | equivalence for the full limit, both colours, and implication for unrestricted squares |
| [OctagonPrice](lean/OctagonPrice.lean), [OctagonMass](lean/OctagonMass.lean) | excess price at a site and total distance |
| [OctagonStability](lean/OctagonStability.lean), [OctagonMatched](lean/OctagonMatched.lean) | finite estimates (9) and (12) |
| [OctagonAverage](lean/OctagonAverage.lean), [OctagonGap](lean/OctagonGap.lean) | bounds (10) and (11) |
| [OctagonOdd](lean/OctagonOdd.lean), [OctagonPeaks](lean/OctagonPeaks.lean) | integral inverse, obstruction (13), and equivalence for reaching the bound at arbitrarily large sizes |
| [ContactPolygons](lean/ContactPolygons.lean), [ContactCount](lean/ContactCount.lean) | the smaller equivalent board, with (2) of the second note |
| [ContactStability](lean/ContactStability.lean), [ContactLimit](lean/ContactLimit.lean) | (1) and shrinking strips on either prescribed colour |
| [NoFillLines](lean/NoFillLines.lean), [NoFill](lean/NoFill.lean) | definition of the four capacities and the strict bound for all real packings |
| [NoFillEdge](lean/NoFillEdge.lean), [NoFillSpread](lean/NoFillSpread.lean), [NoFillAlgebra](lean/NoFillAlgebra.lean) | projected moments, lattice variance, and the cubic obstruction |

From this directory, use the adjacent shared Lean project with Python 3.10 or newer, Lean 4.19.0 and Mathlib v4.19.0.

~~~sh
cd ../lean
lake update
lake exe cache get
lake env python -B ../octagon/lean/verify.py
~~~

With these compiled dependencies already on LEAN_PATH and the matching Lean on PATH, run **python -B lean/verify.py** directly from this directory. This is the route used for the [recorded local test](lean/audit.txt). The script copies 45 shared modules, 6 contact modules from [room](../exact/room/lean), and 50 new modules to a fresh temporary directory. [Replay.lean](lean/Replay.lean) replays local safe declarations in a separate environment that starts with the library imports only. It rejects local axioms and checks the dependency sets of the 22 main theorems against propext, Classical.choice and Quot.sound. This uses the same Lean kernel. The correspondence of the definitions with the intended question still merits independent review.

[algebra.py](algebra.py) separately checks the polynomial identities and rational enclosures using SymPy. [draw.py](draw.py) checks the example by integer determinants and redraws the diagrams with ReportLab. The second note uses [diagram.py](diagram.py) and [shape.py](shape.py). Figure scripts require ReportLab, and are optional. Use normal Python without the optimization flag for these scripts. The figure files are included for building [Octagon.tex](Octagon.tex) and [Polygons.tex](Polygons.tex) with Tectonic.

OpenAI Codex developed the arguments, code and note under user direction. This is a research note for review.
