# Near-linear degree lower bounds for no three in line

[42-page manuscript](Windows.pdf) · [TeX](Windows.tex) · [中文导读](zh.md) · [Finite tests](checks.txt) · [Lean guide](lean/README.md) · [Kernel replay](lean/audit.txt)

17 December 2026. A research draft for review. Alswek directed the project. OpenAI Codex developed the argument, code, Lean files and exposition. The asymptotic proofs are written arguments and await independent checking.

## What can a relaxation see?

On any subset $G$ of the $n$ by $n$ grid, impose Boolean site variables and a zero product for each collinear triple. Include both box inequalities and every line capacity of two. At even degree $r$, test all products of these affine inequalities times squares within total degree $r$. Write $\mathrm{SoS}_r$ for the maximum expected number of selected sites under these tests and the equation tests on [page 2](Windows.pdf#page=2).

Let $d=\lfloor n/(\log n)^6\rfloor$. For every even $r$ from 2 through $2d$, the leading coefficient of $\mathrm{SoS}_r$ on the entire square is 2. On either single colour it is the middle real root $\alpha=1.5768233968738\ldots$ of $401z^3-1744z^2+2240z-768$. Fix any smaller positive coefficient $\beta$. Even the equation $N=\lfloor\beta n\rfloor$ is feasible for large $n$. This includes all directions.

These statements do **not** give a legal set of that size. [Prellberg's Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) asks for the actual one-colour maximum. See the separate [integer lower bound](../../mono/angle160/README.md). The single-colour application here uses the [fractional limit](../../checkerboard/lean/README.md) and [bounded profile](../../checkerboard/wide/solid.md).

## Three results

1. **Prescribed marginals.** On arbitrary $G$, prescribe any masses $p_i\in[0,C/n]$ with fixed slack below two on every line. For large $n$, all first moments can equal $p_i$ exactly at degree $2d$. For integral total $m\ge\rho n$ we can also impose $N=m$. The same functional accepts products involving the inequalities $\eta n+\sum_i a_i(x_i-p_i)\ge0$ for all real $|a_i|\le 1$, with any fixed $\eta>0$. This last family need not hold on any single legal set.
2. **A sharp gap on sparse inputs.** On either board take $0<\beta<b$ where $b$ denotes the corresponding leading coefficient above. There exist $2\lfloor\beta n\rfloor$ sites $U$ with at most four per line, or three if $\beta<3b/4$. Their true maximum is $\Theta(n\sqrt{\log\log n/\log n})$. Yet for every even $4\le r\le 2d$ we have $\mathrm{SoS}_r(U)=|U|/2+o(n)$. Degree $2d$ admits all first moments $1/2$ with the exact half-size equation. Degree four alone gives the matching upper bound up to $o(n)$.
3. **Proof length.** For an entire board and $m=\lfloor\beta n\rfloor$ below its leading coefficient, a refutation in either system on [page 5](Windows.pdf#page=5), if it exists, needs $\exp(\Omega(n/(\log n)^5))$ distinct monomial supports. The sparse sets above give unconditional examples with exponent $\Omega(n/(\log n)^6)$ at a fixed fraction of half their size. The systems, field condition and support-counting convention matter.

## How to read the argument

* [Pages 6–10](Windows.pdf#page=6) turn paired options into parity equations. Short dependencies are excluded, giving a positive moment matrix. An integer determinant argument lets one mixture work for all weighted tests.
* [Pages 11–17](Windows.pdf#page=11) use a shared rotation in both coordinates to allocate whole low-height lines. A bounded number of matching colours gives two options. [Pages 18–27](Windows.pdf#page=18) count short systems of triples after combining windows. The exponent six comes from the sum of two explicit losses on [page 38](Windows.pdf#page=38).
* [Pages 28–30](Windows.pdf#page=28) balance the choices, then use separation to restore every prescribed first moment. [Pages 31–35](Windows.pdf#page=31) use conditional predictions and a signed pair estimate for the sparse examples. [Pages 36–37](Windows.pdf#page=36) restrict expanded monomials.
* [Page 39](Windows.pdf#page=39) illustrates the parity step on the Petersen graph. The ten equations contradict one another when multiplied. The degree-four character matrix is still positive. This example alone does not encode a geometric board.

## Reproduction and limits

Run the following in this directory with Python 3.10 or later. It uses the standard library.

~~~sh
python -B -S check.py
~~~

Compare with [checks.txt](checks.txt). The script checks a 121 by 121 character matrix, 5,000 parity shifts, the single-triple identities, a finite rotation test, two determinant pivots and rational inequalities. It does not sample a board large enough for the asymptotic estimates.

The [Lean directory](lean/README.md) contains proofs of specific finite lemmas. The geometric counts, probabilistic and analytic steps, interpretation in the grid polynomial system, proof-length results and final asymptotic conclusions require the manuscript. No practical threshold, claim of priority or complete formal verification is intended.
