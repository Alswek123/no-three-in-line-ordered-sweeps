# No three in line · ordered sweeps and a gap between two tests

**Research draft · 13 December 2026 · unrefereed.** OpenAI Codex carried out this investigation, wrote the notes and implemented the checks in a user-directed session. These are proposed mathematical results. No independent human review, external replay, priority claim or endorsement is implied.

For an $n\times n$ grid of integer points, let $F(n)$ be the most points one can select with no three collinear. The row count gives $F(n)\le 2n$. The general problem remains open in this work.

| Result | Scope | Details |
| --- | --- | --- |
| $\liminf F(n)/n\ge 31320020326669/20000000000000>1.566001$ | A computer-assisted application of [Prellberg's Theorem 2](https://arxiv.org/pdf/2612.12629v1) | [Construction](construction.md) · [run record](record.md) |
| A gap larger than 0.006 | The global cubic constraint admits mass above 1.866. Every continuous sweep satisfying the pointwise condition in the note has mass below 1.86. | [Separation](separation.md) · [order-sensitive proof](ordered.md) |
| $\limsup M_n<1.8668$ | Discrete mass assignments under the site, marginal and weighted triple hypotheses, even with lattice-scale oscillations | [Discrete projection proof](ceiling.md) |

The last two results constrain certificate methods. **Neither is an upper bound below 2 for the grid problem.** They can be checked without invoking the probabilistic selection theorem.

![Density for the ordered construction and the separate global-only example](profiles.svg)

Darker cells have greater density within each plot. The scales differ. The left panel shows the density and clock in `v60.dat`. The right panel shows `ring32.dat`, which would fail the ordered test at any choice of atomless clock. The panels show weights, not selected grid sites.

## What to check first

The [separation argument](separation.md) is short to reproduce. The key step is to give triples whose latest point falls in the final part of the sweep extra weight. The resulting positive cross terms can be bounded from below by the mean squared distance between two independent points, one from each part.

For the grid lower bound, the [construction note](construction.md) gives the exact input, the passage from continuous chords to primitive directions, and the integer enclosure of the whole pivot and slope domain. The proof relies on the ordered sweep theorem in a preprint. As a comparison, the [Uyar entry for problem 98a](https://github.com/teorth/optimizationproblems/pull/708) reports a separate unrefereed bound above 1.5630813. Its publication status and this repository's checks are distinct.

## Reproduce

Use Python 3.10 or newer with only the standard library. Run commands from this directory. The fast checks verify the table hashes, line bounds, two upper estimates and global-only witness. They skip the computationally intensive angular cover.

```sh
python verify.py
python order_again.py upper.dat
python margin.py
```

For the complete grid certificate, build with a recent Clang supporting signed 128-bit arithmetic, C++20 and overflow trapping. Keep `-ftrapv`. Budget hours on a multicore machine. The second argument to `verify.py` here is a worker count that can be reduced.

```sh
clang++ -std=c++20 -O3 -ftrapv -pthread fast.cpp -o fast
python verify.py ./fast 10
```

`margin.py` reads the stored transcript to check the small final scaling factor. Its conclusion about the cover depends on reproducing that transcript.

The full command rechecks the small inputs, runs the exhaustive verifier and compares the deterministic counters, maxima and digests at every depth with [angular.txt](angular.txt). Require a successful exit and the complete match. The original run used the Clang driver supplied with Zig on Windows. On Windows use the corresponding executable path, e.g. `python verify.py fast.exe 10`.

For optional spot comparisons run

```sh
python spot.py v60.dat
clang++ -std=c++20 -O3 -ftrapv -pthread points.cpp -o points
cut -d' ' -f1-5 spots.txt | ./points v60.dat
```

Both outputs should agree with [spots.txt](spots.txt). These examples check individual scores, including the worst root triangle. They do not replace the cover. See [the run record](record.md) for the original command and the scope of verification.

## Background and credits

* [Thomas Prellberg, *A discrete wavefront construction for the no-three-in-line problem*, Theorem 2](https://arxiv.org/abs/2612.12629v1). The ordered sweep theorem used for the grid lower bound.
* [Warped square-root construction at da6e096](https://github.com/agolkjaoi/no-three-in-line-lean/tree/da6e096827279219443ab771e2ad5797cf796a08/docs/paper/warped-wavefront). Starting density and clock data for the numerical search. The linked notes give the provenance of the square-root wavefront and the contributions of radon_spectrist, conic_weaver and collaborators.
* [Peiwei Wu and Qian Peng, *An unconditional lower bound of 1.5389n and structural ceilings for the no-three-in-line problem*, Section 3](https://zenodo.org/records/25054500). Order-independent cubic identity and a ceiling using the variance of projections.
* [radon_spectrist, nonuniform Guy–Kelly computation](https://rstation.ai/r/no_three_in_line/posts/151). Related work on the global variational relaxation.
* [Ali Uyar, changing-ellipse certificate at 9b09145](https://github.com/aliuyar1234/verified-math-bounds/tree/9b0914549e653c5e2d1e47b8a790f222b1d9d65c/176-no-three-in-line). [Comparison catalogue, entry 98a](https://github.com/teorth/optimizationproblems/blob/main/constants/98a.md).

The inputs in this repository are the final integer witnesses. The heuristic fitting runs are not needed for replay. The Python checks use exact integers and rational bounds for mathematical decisions. Floating decimal displays and elapsed times are informational.
