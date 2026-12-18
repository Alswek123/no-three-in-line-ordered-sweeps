# Two Lean 4 proofs for OEIS A248866

The logarithmic argument establishes $a(n)>(\log n)/8$ for all sufficiently large $n$. The fixed-threshold argument also proves directly that every fixed value occurs only finitely often. Both are unconditional mathematical statements with the standard Lean axioms. The formal proofs share a large part of their construction.

| Entry point | Direct coordinate test | Verifier | Clean build and replay |
| --- | --- | --- | --- |
| [Logarithmic](HeilbronnRate.lean) | [AuditRate.lean](AuditRate.lean) | [verify_rate.py](verify_rate.py) | [78 modules, 1,056 declarations](audit-rate.txt) |
| [Fixed threshold](Heilbronn.lean) | [Audit.lean](Audit.lean) | [verify.py](verify.py) | [64 modules, 980 declarations](audit.txt) |

## Logarithmic theorem

`Heil.log_grid_existence` takes exactly $n$ distinct sites in the $n$ by $n$ lattice. Every ordered triple of distinct members has absolute determinant strictly larger than $(\log n)/8$. The grid uses unit spacing. The use of the natural logarithm agrees with the [paper](../Lattice.pdf).

`Heil.score_log_eighth` proves this lower bound for the optimal score, `Heil.score_rate_ratio` gives the ratio estimate, and `Heil.score_tendsto_of_rate` and `Heil.finite_fibres_of_rate` deduce divergence and finite fibres. The stronger coefficient $245/374-3/\pi^2$ remains outside these proofs. See the [geometry](RateGeo.md), [risk](RateRisk.md) and [joint updates](RateMom.md) notes for parts of the argument.

`verify_rate.py` loads `AuditRate.lean` and `ReplayRate.lean` under the temporary names `Audit.lean` and `Replay.lean`. It checks 35 named targets and replays the local declarations in an environment reconstructed from the external imports. The rate run skipped 777 compiler-generated unsafe or partial auxiliary declarations. None supplies a theorem hypothesis.

## Fixed-threshold theorem

The entry point is `Heilbronn.lean`. The result applies to **every sufficiently large side length** for each fixed natural threshold. A point of the grid has two coordinates in `Fin n`. The determinant is integral, and its absolute value equals twice the Euclidean triangle area in lattice units.

## Statements

* `Heil.grid_existence` proves that for every natural B there exists N such that for every n ≥ N there is a subset of exactly n sites in the n by n grid with absolute determinant strictly greater than B on every ordered triple of pairwise distinct members. The first check in `Audit.lean` states this entirely in terms of coordinates, finite sets and integer arithmetic.
* `Heil.score` in `GeoScore.lean` takes the maximum of the minimum absolute determinants over all n-element subsets. The minimum of the empty list of determinants is defined to be zero for the extension to n below 3.
* `Heil.score_tendsto` proves `Filter.Tendsto Heil.score Filter.atTop Filter.atTop`.
* `Heil.finite_fibres` and `Heil.no_recurrence` exclude even a single infinitely recurring value. In particular this rules out the proposed two recurring values for A248866 under the stated determinant convention.

This fixed-threshold argument gives no uniform logarithmic rate or usable numerical starting index. Stronger claims in the accompanying research manuscript require their own verification.

## Verification

This repository supplies a Lake file for a fresh installation. With Lake, Git and Python on the search path, run the following commands in this directory.

~~~sh
lake update
lake exe cache get
lake env python -B -X utf8 verify_rate.py
lake env python -B -X utf8 verify.py
~~~

The recorded runs used the local prebuilt Mathlib. The Lake commands describe the setup for readers without it. The sources here use LF line endings. The archive prepared on Windows used CRLF for source files. The SHA-256 manifest here covers the repository copy.

Use Lean 4.19.0 and matching prebuilt Mathlib with its dependencies. At the original workspace location the scripts discover the existing toolchain automatically. For a separate installation put Lean on PATH and the prebuilt Mathlib paths on LEAN_PATH. Alternatively run the verifier through `lake env` from a project already provisioned with these versions. The scripts do not fetch packages.

```sh
python -B -X utf8 verify.py
```

The verifier makes a fresh temporary directory under the source directory and builds local modules from source in dependency order. It invokes Lean with one thread per compiler process. Set the environment variable `HEIL_JOBS` to 1 for serial compilation. The default is 3. A custom executable can be specified with `HEIL_LEAN`. The environment variable `HEIL_EXTERNAL=1` selects the supplied LEAN_PATH even when the local Mathlib fallback exists.

`Audit.lean` prints the definitions and axiom dependencies of 35 named results. `Replay.lean` reads the freshly compiled modules, rejects local axioms, reconstructs the environment from library imports and replays local kernel declarations. It skips unsafe or partial compiler auxiliaries. It checks that the named results are theorems and that their transitive axiom dependencies lie in the standard set `propext`, `Classical.choice`, `Quot.sound`. These two audit files are separate from the proof. The transcript is in `audit.txt`.

## Proof guide

1. `Grid.lean`, `GeoScore.lean` and `Risk.lean` specify the board and the lexicographic column order. For mass m = 1001/(1000 n), the squared mass times the number of earlier bad pairs through any pivot is at most 0.7 log n eventually. The divisor and column arguments include ties and vertical triples.
2. `Sweep.lean` specializes the finite adaptive scan of `Plan.lean`. The algorithm splits a line of primitive height at most H into two nearly equal sets, each with capacity one. Above H it uses a witness for either collinearity or a small determinant with all three pair heights above R. A previously selected point within maximum distance BR prevents a new success. Here H = 10^60 and R = floor(n^(1/6)). `Chosen.lean` proves that every reachable final selection is safe when H ≤ R.
3. `Average.lean` constructs the positive linear expectation by finite branching. The tilted product estimate in `Tilt.lean` follows from the one-trial inequality of `Bundle.lean` and the accumulated pair fees in `Joint.lean`. A positive hit probability p incurs the fee −log(1−p). The inequality in `Deleted.lean` detects a large total fee through weights omitting all updates from the group being tested.
4. The four loss bounds are estimates for the expectation weighted by the final pivot weight divided by its initial mass. `Risk.board_growth` uses moment 200. `Risk.board_near` counts the neighbourhood of the pivot. `Board.line_loss` uses moments 2000 and 80 on the two kinds of line groups. `Mom.board_cross` uses moment 60 for the global stop, with common witnesses counted separately.
5. `Risk.finish` converts the total loss of at most 5/10000 per pivot to an expected count strictly above n. `Heil.eventually_safe` discharges all hypotheses, including size conditions, in the same cofinite range. Passing to an n-element subset preserves the determinant bound.

The auxiliary notes `Geo.md`, `Risk.md` and `Mom.md` describe the component interfaces. The complete theorem and its audit are the reference for the assembled result.

Research directed by Alswek. The Lean proof and its fixed-threshold argument were developed with OpenAI Codex. Some elementary grid and divisor computations adapt prior local plane26 colourings modules. The replay driver adapts the local circles26 audit. Formal checking concerns the statements above. No claim of independent expert review, priority or verification of the full manuscript is made.
