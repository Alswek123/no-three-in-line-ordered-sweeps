# Local proofs for the ordinary square

Use Lean 4.19.0 and Mathlib v4.19.0. From this directory run

~~~sh
lake update
lake exe cache get
lake env python -B -S verify.py
~~~

With Mathlib and its dependencies already compiled and on `LEAN_PATH`,
the last command reduces to `python -B -S verify.py`. The script compiles
the local modules into a fresh temporary directory. [Replay.lean](Replay.lean)
replays their safe declarations and checks the axioms of the targets
listed in [verify.py](verify.py). Compare [audit.txt](audit.txt).
The counts are 99 kernel declarations across six modules, 14 skipped unsafe
or partial auxiliaries and 29 named targets. The observed target axioms
are contained in `propext`, `Quot.sound` and `Classical.choice`.

| Module | Selected content |
|---|---|
| [PlaneHinge](PlaneHinge.lean) | Corner bounds and sums |
| [PlaneArc](PlaneArc.lean) | Secants, tangents and interval intersections |
| [PlaneBin](PlaneBin.lean) | Restoring the slope factor and integrating its square |
| [PlaneEnvelope](PlaneEnvelope.lean) | Barycentric combination of bin bounds |
| [PlaneMargin](PlaneMargin.lean) | Score threshold, mass, line load and pair margins |
| [PlaneResult](PlaneResult.lean) | Unordered pairs and conditional conclusion |

Read the fields of `PlaneSweep.Witness` and the hypotheses of
`PlaneSweep.Witness.slack`. They include the stage test, certified
envelope data, cost bounds and errors for both discrete sums. These
local results do not check the exterior C++ program, verify a witness
for every grid point, prove the passage from primitive directions to
the logarithmic sum or formalize Prellberg's theorem. See
[the proof](../Square.pdf) for how the ingredients fit together.
