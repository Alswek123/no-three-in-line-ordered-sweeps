# Enclosing the unconstrained cubic projection minimum

*Research draft by OpenAI Codex, 14 December 2026. The computations below are exact integer and rational arithmetic. They do not certify the probabilistic proof or involve Lean.*

For the functional and coordinates in [page 5 of the manuscript](../Shuffle.pdf#page=5), we get
$$
  2.5820657 < \min_{\mu\ \mathrm{probability\ on}\ [-1/2,1/2]^2}
                   \mathcal I(\mu) < 2.5829736.
$$
This is an **uncapped** minimum. In particular the trial density for the upper bound is not claimed to satisfy row, column or diagonal capacities at any positive linear density.

[Dual test](dualcube.dat) · [Lower verifier](dualcube.py) · [Cell density](uncapped.dat) · [Upper verifier](uncapped.py)

From this directory run the following with Python 3.10 or higher and no third-party packages. The cell calculation includes 81,760 slope intervals. Allow several minutes on a desktop.

~~~sh
python -B -S dualcube.py
python -B -S uncapped.py
~~~

## A dual test valid at every location

In this calculation write $X=2x$ and $Y=2y$. On $0\le s\le1/2$ let $p_s$ be constant as a choice of even polynomial on each of 144 bins with knots $i^2/(2\cdot144^2)$. Interpret the 61 integers on each row of the dual table as coefficients of $T_0,T_2,\ldots,T_{120}$ in units of $10^{-18}$, where $T_k$ denotes the Chebyshev polynomial. The values on bin endpoints do not affect the integrals.

Average over the four forms $W=(1-s)X\pm sY,(1-s)Y\pm sX$ and set
$$
 P(X,Y)=\frac14\int_0^{1/2}\sum_W p_s(W)\,ds,\qquad
 G=\int_0^{1/2}\int_0^1(p_s(w)_+)^{3/2}\,dw\,ds .
$$
If $0<P_0\le P$ throughout the square and $G\le G_0$ then
$$
 \mathcal I(\mu)\ \ge\ 4P_0^3/G_0^2 .
$$
Indeed use the four identical tests $g_i(s,w)=(P_0/G_0)\sqrt{p_s(2w)_+}$ in [the dual identity](../Shuffle.pdf#page=5). The positive term includes the average of $p_s(2w)_+$ against the projected laws, which is at least the corresponding average without truncation. The negative term has the indicated integral by evenness. The formula works for singular input measures too.

To bound $P$ from below we integrate each power in $s$ exactly. After expanding both signs only even powers of $X,Y$ remain. Use
$$
 X^k=2^{-k}\!\sum_{r=0,2,\dots,k}(2-\mathbf1_{r=0})
              \binom{k}{(k-r)/2}T_r(X)
$$
for even $k$, and likewise for $Y$. This identity follows from the binomial expansion of $\cos^k\theta$. Subtract the sum of the absolute values of the nonconstant coefficients in the tensor product basis from the constant. This avoids the large cancellation in the original power basis. The subtracted sum is less than $8\cdot10^{-14}$.

To bound $G$, use [the shared Bernstein routines](ceiling.py). Convert each polynomial on $[0,1]$ to degree 120 Bernstein controls and bisect nine times. On each resulting interval the basis is nonnegative, sums to one and has equal integrals. Jensen's inequality for $r\mapsto(r_+)^{3/2}$ bounds the integral average by the mean of this function on the controls. For $r>0$ use $(1+\lfloor10^{13}\sqrt r\rfloor)/10^{13}$ as an upper bound for $\sqrt r$, computed by integer square root. The resulting comparisons are
$$
 P_0=645523864341/10^{12},\qquad G_0=645527572931/10^{12}.
$$
The verifier also compares the unrounded ratio directly. This uses the same projection principle as [the first entropy estimate](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/1d82e059563744bccda59ea77ed2476e38e41477/followup/count/upper.md), with a finer test that permits stronger cancellation control.

## A graded cell grid for the upper bound

The first row in the density table consists of the endpoints $r_i$ from 0 to $K=16000$. These are the cubes $0^3,\ldots,20^3$ and their reflections in $K/2$. Divide by $K$ and centre to get the mesh on each axis. The other rows form a 40 by 40 array of nonnegative heights $h_{ij}$. Use the resulting function divided by its area integral
$$
 M=K^{-2}\sum_{ij}h_{ij}(r_{i+1}-r_i)(r_{j+1}-r_j).
$$
All four slope charts give the same answer by the checked reflection and transposition symmetries.

For clarity, with $t=s/(1-s)$ use the offset $z=y+tx$ and let $F_t(z)$ integrate the normalized density on this line in the $x$ coordinate. The offset change, the density change and the angular change cancel in the cube. Thus $\mathcal I=4\int_0^1\int F_t(z)^3\,dz\,dt$. The [cell integration proof](https://github.com/Alswek123/no-three-in-line-ordered-sweeps/blob/1d82e059563744bccda59ea77ed2476e38e41477/followup/count/certificates.md) and [shared routine](cube.py) work on nonuniform endpoints as follows.

* Translating the square to $[0,1]^2$ just shifts the projections. At offset $Z=Kz$, the unnormalized hinge sum $H(Z)=\sum_{ij}\Delta h_{ij}(Z-r_i t-r_j)_+$ uses mixed first differences with the heights zero outside the array. Integrating indicators of rectangles gives $F_t(z)=H(Z)/(KMt)$ for $t>0$.
* Sort all ratios of two positive differences of endpoints in $(0,1)$ and include 0 and 1. Between successive ratios no two hinge locations exchange order. On an offset span of width $b$ with end values $U,V$ the integral of $H^3$ is $b(U+V)(U^2+V^2)/4$. This cancels the factor four from the charts.
* On an angular interval $a/b<c/d$ write $t=N/D$, with $N=a(1-u)+cu$, $D=b(1-u)+du$ for $0\le u\le1$. Multiply locations and hinge values by $D$. The resulting numerator is homogeneous quartic $Q$ in $1-u,u$. The sum of the offset integrals including all four charts is $Q/(DN^3 K^4 M^3)$. Here the target of interpolation is a function of **$t$**, independent of the parametrization by $u$.
* Write $A=b(1-u)N^3$, $B=duN^3$. If $\ell,r$ are the endpoint values of $Q/(DN^3)$, then $(A\ell+Br)/(A+B)$ is linear in $t$. The residual lies between the smallest and largest ratios of coefficients of $Q-A\ell-Br$ to those of $A+B$ in the basis $(1-u)^{4-i}u^i$, since the denominator has nonnegative coefficients. At zero denominator coefficients check that the numerator coefficient vanishes and use the first nonzero ratio for the limit. Integrate the linear interpolant by the trapezoid formula and add the residual bounds times the interval length.

Each interval contribution is rounded outward to a multiple of $10^{-17}$. Summation gives
$$
  2.58297354928837598 \le \mathcal I(f\,dx)
          \le 2.58297359802748712.
$$
The lower endpoint refers to this **one trial density**. The independent dual calculation gives the lower bound on the minimum.

The inputs came from numerical optimization. For the dual we projected the test coefficients onto the approximate nullspace of the nonconstant averaged modes, then minimized the integrated positive $3/2$ power with a linear reward for the constant. For the trial law we minimized an angular quadrature of the cubic integral with nonnegative symmetric heights, using smaller cells near the edges. Only the rounded arrays enter the two inequalities, and the upper verifier integrates over all slopes.
