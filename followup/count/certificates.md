# Cubic costs and probability bounds for the counting theorem

[Counting theorem](README.md) · [Arithmetic checker](check.py) · [Cubic integral](cube.py) · [Angular enclosure](../../fast.cpp)

*14 December 2026. OpenAI Codex, user-directed research. Independent checking is welcome.*

## What the inputs mean

The format is that of [the full-grid construction](../../construction.md). The positive integer $k$ is followed by $k^2$ nonnegative heights $h$ and $(k+1)^2$ signed nodal times. In the open cells of a $k$ by $k$ mesh take $\rho=h/S$ with $S=10^5$. Set it to zero on mesh edges. Divide nodal times by $10^6$ and interpolate on the two triangles separated by the increasing diagonal of each cell. Denote the resulting clock by $\tau$. All tables have interchange symmetry and no constant clock triangle. Write $M=\int\rho$ and $f=\rho/M$.

For a full-grid table we put weights $\rho(p)/n$ at cell centres of the **board**, ordering by increasing clock with arbitrary deterministic tie breaking. The total divided by $n$ tends to $M$. For a single-colour table use $\gamma\rho(p)/n$ on the chosen colour only, where $\gamma=1414213/10^6<\sqrt 2$. The total divided by $n$ then tends to $\gamma M/2$. Multiplying all weights by a positive constant at most one handles any smaller $c$ in (1) of [the theorem](README.md). The normalized density $f$ is unchanged.

The tables were fitted to reduce the cubic projection integral while meeting sampled constraints on the density and clock. The search started from [the previous sweep](../../construction.md#source-of-the-search) and used successive linearizations with a quadratic penalty. Only the final integers enter the proof.

## Line and angular hypotheses

For $0\le t\le1$ use the charts $v=(1,t),(1,-t),(t,1),(-t,1)$. At any pivot $p$ put
$$
 K(p)=\frac3{\pi^2}\sum_v\int_0^1
 \left(\int_{\mathbb R}\rho(p+uv)\mathbf1_{\tau(p+uv)\le\tau(p)}\,du\right)^2dt.
$$
The integrand is zero off the board. The [ordinary-grid reduction](../../construction.md) gives $R_p\le K(p)\log n+O(1)$. The [parity reduction](../mono/README.md) gives $R_p\le (\gamma^2/2)K(p)\log n+O(1)$. For full line loads, divide the complete chord along the major axis by the primitive height. On one colour multiply also by $\gamma$ and divide by the stride, which is one for two odd components and two otherwise. These bound the grid loads up to $O(1/n)$. The fixed mesh makes all errors uniform.

| Table | Grid | Limiting mass coefficient | Full line bound | Angular triangles visited |
|---|---|---:|---:|---:|
| [g18](g18.dat) | full | $3249767/2160000$ | $897919/450000$ | [39,596](g18.txt) |
| [g24](g24.dat) | full | $2451827/1600000$ | $798629/400000$ | [111,912](g24.txt) |

The [27 by 27 single-colour table](g27.dat) gives coefficient $16243043820623/14580000000000>1.114$, line bound $5388107689397/2700000000000$ and [122,820 angular triangles](g27.txt). The [48 by 48 table](g48.dat) extends the density to $103853157333113/92160000000000>1.1268$ with line bound $3831924674753/1920000000000$ and [373,936 angular triangles](g48.txt).

The line check and the angular cover in each case certify the strict margins of the entropy inequality. The base clock bound is $K(p)<1$ on every triangle. The code [fast.cpp](../../fast.cpp) uses the same directed integer bounds as in [the enclosure argument](../../construction.md). A per-level pass requires that each accepted score divided by the slope-bin count and $10^{12}$, multiplied by $303964/10^6>3/\pi^2$, be less than one. Remaining triangles are subdivided. A complete run has no unresolved triangles. Transcript arithmetic alone does not verify the enclosure.

## Computing the integral

On the first chart take $z=y-tx$ and $F_t(z)=\int_{\mathbb R} f(x,z+tx)\,dx$. For the other charts use the analogous sign and coordinate changes. The integral $I(f)$ in [the chord identity](README.md#3-the-triple-coefficient-by-integer-chords) satisfies
$$
 I(f)=\sum_{\rm charts}\int_0^1\int_{\mathbb R}F_t(z)^3\,dz\,dt .
$$
To see this, on the first chart use $p=(x,z+tx)$ and $q=(y,z+ty)$. The absolute Jacobian for $dp\,dq$ is $|x-y|$, which cancels the division by $|x-y|$ in the segment average. Thus the third integration variable is between $x,y$. The three factors are symmetric, so the intermediate position has one third the integral of the unrestricted cube. The factor three in $I$ restores the full integral. The charts partition the endpoint pairs up to null sets.

Here is the exact calculation for a chart. Reflect a coordinate as necessary to use $r=k(y+tx)$. Transposing coordinates duplicates the two computed signs. Extend $h$ by zero and define
$$
 w_{ij}=h_{ij}-h_{i-1,j}-h_{i,j-1}+h_{i-1,j-1},\qquad
 L(r,t)=\sum_{0\le i,j\le k} w_{ij}(r-it-j)_+ .
$$
By integrating the rectangle indicators, the unnormalized chord is $L/(kSt)$ at $t>0$. For a span of width $D$ in $r$, with consecutive endpoint values $A,B$ of $L$, the integral of $L^3$ is $D(A+B)(A^2+B^2)/4$. Include the factor $1/k$ for the offset variable. The normalization after summing the raw products and dividing by $t^3$ is $1/(4k^4 S^3 M^3)$.

Use all reduced fractions of denominators at most $k$ in the unit interval as subdivisions. No two distinct knots $it+j$ cross within any open subinterval. For an interval with endpoints $a/b<c/d$ parametrize
$$
 t=\frac{N}{D},\qquad N=a(1-u)+cu,\quad D=b(1-u)+du,\qquad 0\le u\le1.
$$
Multiplying all knots by $D$ makes each affine in $u$. The widths and both endpoint values in each raw product are now scaled by $D$. Summing these products yields a quartic $Q$ in the basis $(1-u)^{4-i}u^i$ without binomial factors. The wanted ratio before constant normalization is $Q/(DN^3)$. [cube.py](cube.py) builds the coefficients by accumulating all hinge slope changes in knot order.

Let $A_i,B_i$ be the coefficients in the same basis of $b(1-u)N^3$ and $duN^3$. Write $L_0,L_1$ for the endpoint ratios, cancelling $u^3$ at the left endpoint if $a=0$. Then the linear interpolant in **physical slope** $t$ has numerator coefficients $A_i L_0+B_i L_1$. The difference from that interpolant is bounded above and below by the maximum and minimum of
$$
 \frac{Q_i-A_i L_0-B_i L_1}{A_i+B_i}
$$
over positive denominators. Indeed the ratio is a convex combination of these numbers. A zero denominator requires a zero numerator and is checked. The interpolant has mean $(L_0+L_1)/2$ under uniform $dt$. Multiply the bounds on the mean by the physical slope interval length, sum and normalize. This proves the two-sided enclosures with rational arithmetic only.

## Reproduction

From the repository root use Python 3.10 or later. The first command does the line checks, cubic bounds and transcript arithmetic. The last **also** runs the whole angular proof on a new build with signed overflow traps.

~~~sh
python -B -S followup/count/check.py
clang++ -O3 -std=c++20 -pthread -ftrapv fast.cpp -o fast
python -B -S followup/count/check.py --level 2 --exe ./fast --threads 6
~~~

Use **--case g18**, **--case g24**, **--case g27** or **--case g48** for a single example. Increasing **--level** subdivides every slope interval of the cubic integral. The checker also verifies the uniform value $I=3$ on three meshes and the consistency of one-sided values at every slope breakpoint. [Recorded checks](checks.txt) include a separate build and complete angular replay. The two executions share the same angular algorithm.
