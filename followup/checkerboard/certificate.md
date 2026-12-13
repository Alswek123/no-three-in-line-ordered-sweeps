# Exact numerical bounds for the two limits

**Update.** The later [cubic-field certificate](exact/README.md) gives a proposed proof of equality with the upper coefficient for four directions. We retain the step densities below as independent bounds, particularly for the all-slopes relaxation.

For the [four-direction limit](README.md) we get

$$
 1.5768225933 < \frac{10091664598305069}{6400000000640000}
 \le \lambda \le \alpha < 1.5768233969 .
$$

The outer interval has width $0.0000008036$. The upper bound follows from [Aujla, Prellberg and Sandhu, Theorem 1.3](https://arxiv.org/pdf/2609.12340#page=3) on dividing by $n$ and applying convergence. It uses [Prellberg's certificate](https://arxiv.org/abs/2605.09215). Their $\alpha$ is the middle real root of $401t^3-1744t^2+2240t-768$. None of the numerical observations establish equality with this root.

The [fractional limit with every slope included](all.md) satisfies a separate bound

$$
 1.5768198994<\frac{504582367837773}{320000000000000}
 \le\lambda_\infty\le\lambda .
$$

In particular the two limiting coefficients differ by less than $0.0000034975$. The second witness, with side 800 and height at most 24, passes all projections, including the 85 additional symmetry types that need a direct check. Among those 85 the largest ratio of peak density to the allowed cap occurs at $(3,1)$ and equals $3999999999999/4000000000000$. See [all_check.py](all_check.py). The first witness is only used for the four named directions.

## How to check the lower bounds

Run these commands in this directory using Python 3.10 or later. No numerical library is required.

~~~sh
python verify.py
python all_check.py
~~~

The files [witness.txt](witness.txt) and [all.txt](all.txt) each describe a step density in the unit square. The first line gives $h$ and $D$. Divide the square into $m=2h$ rows and columns of equal cells. Each subsequent pair $k,w$ specifies height $w/D$ for all cells of orbit $k$. Missing keys mean zero height.

For cell indices $x,y$ starting at zero let $i,j$ be $\lfloor|2x+1-m|/2\rfloor,\lfloor|2y+1-m|/2\rfloor$ sorted into descending order. Then $k=i(i+1)/2+j$. In particular the density has all square symmetries. This reduces the tests to one axis and primitive normals $(a,b)$ with $a\ge b>0$.

* The mass is the sum of all cell numerators divided by $m^2D$. The peak axial density is the largest row sum of numerators divided by $mD$.
* For $(1,1)$ each cell contributes a triangular hat in the intercept variable, centred at $(x+y+1)/m$ with peak $w/(mD)$. The projected density is piecewise linear with breakpoints at integer multiples of $1/m$. Its maximum is therefore the largest total numerator on any cell diagonal $x+y=\mathrm{constant}$ divided by $mD$.
* For $(a,b)$ in general, its value from one cell at intercept $l/m$ is

$$
 \frac{w}{mDab}\max(0,\min(t,a+b-t,b)),\qquad t=l-ax-by .
$$

This follows by convolving two interval densities of lengths $a/m$ and $b/m$. Again it suffices to check integer knots. At integer $t$ the kernel in the numerator is the convolution of two strings of ones of lengths $a,b$, shifted by one index. Two running sums implement the convolution. The common shift has no effect on the maximum.

If the step density is bounded by $H$, its $(a,b)$ projection is bounded by $H/a$, by solving for the first coordinate and integrating over the second. This makes the [all-slopes test](all.md) finite. A normal has cap 1 when both coefficients are odd and 2 otherwise.

The four-direction witness has $m=1600$, $D=10000000001$ and 1,828 nonzero orbits. Its maximum row numerator is 32,000,000,000,026 and maximum diagonal numerator is 16,000,000,000,038. Both pass their respective bounds $2mD$ and $mD$. The [checker](verify.py) reconstructs all cell weights using integer square roots and exact integer operations.

## Finite tests

[finite.py](finite.py) independently assembles the original four-direction LP on the board without symmetry reductions. Sample numerical values of $L_{\rm mono}/n$ are shown below. These are consistency tests. Neither proof uses a fitted trend.

| $n$ | even | odd |
| ---: | ---: | ---: |
| 5 | 1.4400000000 | 1.6000000000 |
| 16 | 1.5681818182 | 1.5681818182 |
| 31 | 1.5743300905 | 1.5741935484 |
| 64 | 1.5763276019 | 1.5763276019 |
| 127 | 1.5766445251 | 1.5767992084 |
| 128 | 1.5767241100 | 1.5767241100 |

## Search and verification

[search.py](search.py) is an optional floating-point search using NumPy and SciPy. The two witnesses can be sought with **python search.py 800** and **python search.py 400 --all**. The second command adds a height cap and two extra normals to the optimization. It does not enforce every constraint. Solver versions and choices among optima may change the candidate or produce failures. Run the appropriate checker with the new candidate file as argument. The stored rational certificates alone support the claimed lower bounds.
