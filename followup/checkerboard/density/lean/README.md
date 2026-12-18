# Kernel checks for the density note

Use Lean 4.19.0 and Mathlib v4.19.0. In this folder the following commands supply the build environment and run both independent project builds.

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
lake env python -B -S ../outerlean/verify.py
~~~

With the matching version already built and available on `LEAN_PATH`, the two Python entry points can also be run directly. Each compiles in a fresh temporary directory. Keep the structure of the repository or of the standalone archive. The outer build reads common sources from [the earlier checkerboard proof](../../lean) and the [31-triangle variant](../../exact/room/small/lean). Its four replacement proof files are [Data](../outerlean/Data.lean), [Finite](../outerlean/Finite.lean), [Moments](../outerlean/Moments.lean) and the audit driver [AreaReview](../outerlean/AreaReview.lean). The shared 31-triangle data are never imported by the new build.

## Finite results

[verify.py](verify.py) checks all eight modules. [Replay.lean](Replay.lean) replays the safe declarations in a library-only environment and inspects the axioms of 37 named results, permitting only `propext`, `Classical.choice` and `Quot.sound`. The [audit](audit.txt) records 86 declarations and 73 skipped unsafe or partial compiler auxiliaries.

* [GridShifts](GridShifts.lean) proves the identity between the sum of squared translated counts and difference multiplicities. [GridEnergy](GridEnergy.lean) supplies a rational-score criterion for a multiplicity of at least 25.
* [GridPairs](GridPairs.lean) proves that the endpoints of pairs of a fixed nonzero displacement cannot overlap under the determinant version of no three collinear. [GridNearby](GridNearby.lean) counts the even shifts and obtains the conditional short-vector conclusion.
* [GridGroups](GridGroups.lean) defines groups by recursive deletion and proves an extraction lemma. [GridScore](GridScore.lean) bounds the score lost under deletion. [GridPack](GridPack.lean) proves `robust`, `radius_small` and `radius_ten` for a rational test and a fixed finite board. The latter two have hypotheses including score at least $24.11865 K^2$, test at most $125K/n$, the finite size bound and the integer scale. They return groups at radius $2a$, so the caller chooses the indicated floor for $a$.
* [GridPeak](GridPeak.lean) gives the consequences of the band inequality (1) of the paper, including the modular loss at 62, the count of 63 and the upper packing rate. It does not establish the geometric or algebraic-number-theory premises of (1).

## New outer law

The [other verification script](../outerlean/verify.py) uses [encode.py](../outerlean/encode.py) to check byte equality between the encoding of [outer.txt](../outer.txt) and the Lean data. It recompiles all 25 modules and replays 691 declarations, with 1,717 skipped unsafe or partial compiler auxiliaries. [The log](../outerlean/audit.txt) lists the six inspected theorems.

The new data give positivity, nondegenerate uniform triangles in the unit square and the continuous projection identities. The earlier continuous optimum theorem also compiles and replays with these data in place of its outer law. Its own middle construction is unchanged. This build does not connect the peak, the 16 new middle triangles, the 179 other normal directions, or sampling to the integer conjecture.

The limiting arguments, point counts, sequential probability argument, the analytic verification of the score and the multiple-vector selection in the last section of the paper are outside the two formalizations.
