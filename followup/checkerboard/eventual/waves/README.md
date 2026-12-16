# Oscillations and sharp upper bounds in the checkerboard LP

[Waves, 12 pages](Waves.pdf) · [Peaks, 9 pages](Peaks.pdf) · [中文导读](zh.md) · [Preceding finite formula](../Exact.pdf)

*16 December 2026. Proposed mathematical proofs for independent review. OpenAI Codex developed the arguments, programs and drafts in a user-directed investigation.*

## What the finite values do

On one colour $e$ of the zero-based $n$ by $n$ board give the sites nonnegative real weights. Limit the weight of each line to two. Let $V$ be the maximum total, either with the four basic directions (rows, columns and slope $\pm1$) or with every slope tested. An optional unit cap may also be imposed at every site. Let $\alpha=1.5768233968738\ldots$ be the middle root of $401t^3-1744t^2+2240t-768$.

[Waves](Waves.pdf) derives the leading term of $Z=n(V-\alpha n)$ with error $O(1/n)$, using two phases and a correction for the index parities. The first page illustrates the three different shapes. The proof uses [eventual equality and the finite reduction](../). [Peaks](Peaks.pdf) gives finite upper bounds directly, independently of the unknown threshold in that reduction.

| Type | Limiting minimum of $Z$ | Limiting maximum of $Z$ | Mean of $Z$ | Exceptions to the strict upper bound for $n\ge2$ |
|---|---:|---:|---:|---|
| Even | −2.205681 | −1.107302 | −1.853116 | Side 14, four directions only |
| Odd fat, $e=0$ | −3.067914 | 0.156351 | −1.885530 | None |
| Odd thin, $e=1$ | −3.189946 | 0.553651 | −2.069815 | Side 5, both problems |

The columns show rounded values. The strict upper comparison uses the **exact** limiting maxima in Peaks, page 1. The best constant in $V\le\alpha n+C/n$ across all types and all sides $n\ge2$ is $C=40-25\alpha$, attained at side 5, colour 1.

Among odd sides the smaller colour has the **larger LP value about 46.6023% of the time**. The limiting frequencies above $\alpha n$ are about 1.35381% and 0.74097% for the fat and thin colours respectively. These are areas computed from the phase functions. The relative frequencies persist on every infinite arithmetic progression of odd sides.

There are infinitely many sides on which even the fractional floors on both colours are one below $\lfloor\alpha n\rfloor$. These sides have density zero. An [earlier integer argument](../../wide/parity-cut.md) excludes the ordinary floor on a positive-density set by using additional information about individual integer masses.

## A direct finite check

For $2\le n\le1000$ the entire list of $(n,e)$ above the limiting line is

$$
 (5,1), (189,0), (293,0), (397,0), (501,0), (709,0), (865,1), (931,1).
$$

Every case on the list has matching upper prices and lower weights, also with all slopes. See Peaks, page 8 for the exact fractions. All other boards in that interval have direct four-direction upper certificates below the line. This comparison does not require the asymptotic expansion.

We also supply [exact values and packings](Waves.pdf#page=12) for the four sizes in [Prellberg's Table 2](https://arxiv.org/pdf/2605.09215v2#page=10).

| $n$ | Exact fat LP value | Packing data |
|---:|---:|---|
| 81 | 823984/6453 | [564 sites](board81.txt) |
| 161 | 432334/1703 | [1,204 sites](board161.txt) |
| 241 | 13232804/34823 | [2,048 sites](board241.txt) |
| 321 | 41991480/82961 | [3,276 sites](board321.txt) |

## Verification

Python 3.10 or later, standard library only. Run from this folder.

```text
python -B -S verify.py
python -B -S rays.py
```

* [Main checks](checks.txt) include extrema, enclosed areas, the price perturbation bounds, the large-side sieve, all 35 upper comparisons remaining above 1000, and a complete direct check of the crossing list through 1000. The solver is used for sample comparisons in the main checks. The finite census alone can be run as `python -B -S census.py` and does not call the solver.
* [Second lower calculation](rays.txt) uses only the weight files, ordinary centred coordinates and primitive differences to every later point. It can take several minutes. The first calculation enumerates primitive directions up to a rigorous cutoff from the site cap. The two calculations use the same input weights.
* [partition.py](partition.py) and [peaks.py](peaks.py) use arithmetic in the ordered cubic field in [algebra.py](algebra.py). [census.py](census.py) checks the finite covers by integers. The data formats are explained on pages 8–9 of Peaks.

### Optional generation

From a checkout, `python -B -S coefficients.py` regenerates the upper tables using the [earlier witness directory](../../boards/fractional) and the exact solver. Run in a scratch copy to keep the original data. [generate.py](generate.py) uses NumPy, SciPy and python-flint for the search for odd-board packings. Each search uses the side, colour and site-cap denominator, for example `python -B generate.py 189 0 2`. Different search bases may give different weights. Only the exact checks are used as evidence. [figures.py](figures.py) requires ReportLab to regenerate the plots before typesetting the TeX files.

These proofs are separate from the [Lean verification of the limiting slope](../../lean). They leave the lower bound in [Prellberg's integer Conjecture 2](https://arxiv.org/pdf/2605.09215v2#page=9) open.
