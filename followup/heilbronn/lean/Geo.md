# Lean 4 geometry for the Heilbronn scan

The standalone dependency chain is Grid → GeoCount → GeoLine → GeoIncidence → GeoPencil. All five files compiled using the local Lean installation via check.py. No probabilistic hypotheses occur in the geometry.

* GeoCount — a coordinate bucket argument adapting the elementary gcd separation in ArcColour's ArcColumn.lean. The first coordinate in a bucket determines the entire point when the projected line direction is nonzero.
* GeoLine — areaFiber_card bounds any signed determinant level set by 1+⌊(n−1)/h⌋ for distinct endpoints of height h. The corollaries line_card and nearFiber_card give at most n collinear points and at most 2B(1+⌊n/h⌋) points of determinant in absolute value 1 through B. Theorem dist_le_height_mul proves distance ≤ hB for any such nonzero interaction.
* GeoIncidence — grid line rebasing, unique intersection for distinct lines and invariance of primitive height along a line.
* GeoPencil — at most 4(2h+1) distinct lines of height h and (2H+1)² distinct lines of height at most H through any pivot. The signed primitive direction map uses exact integer division, allowing both signs of a direction.

These are deterministic lemmas only. They do not imply the existence of the required set on their own.

GeoTail.lean compiled next. highPencil_mem characterizes all distinct lines of height exceeding H passing through i. For H > 0, highPencil_cube and highPencil_four bound the respective sums of (card L / n)^3 and (card L / n)^4 over that set by 96/H, via the bound of 12h lines per positive height h and a telescoping sum.

GeoBucket.lean compiled after GeoTail. half L b uses a fixed subset of floor(card L / 2) and its complement. share_three is the collinear pigeonhole theorem. share_mem gives same-half propagation. lowBuckets v H comprises the two halves of every low line through v, even halves omitting v. The cardinality is at most 2(2H+1)².

GeoPrice.lean and GeoDual.lean compiled with GeoTail and RiskDivisors. Theorem pCharge_dual sums over all i outside the line vw with arbitrary exceptional set S. The modified reciprocal height pCharge S v i assigns 1 on lines through v and another point of S. For distinct v,w and any integer R > 0 the sum of the two prices multiplied pointwise is bounded by ((2R+1)² + |S|)² + 2n(|S| + 24(1+log n))/R. The first term counts a single intersection per pair of short or exceptional lines. Else one price is at most 1/R, allowing the single-pivot bound pCharge_sum.

The modules GeoLowLoss → GeoHighLoss → GeoLoss compiled. In namespace Heil the entry points are

* eventually_low_loss for every sufficiently large n and every v : Site n, summing 2 ((|L| m + 2000 β) / (3/4))^2000 over lowBuckets v (10^60) gives at most 1/10000.
* eventually_high_loss for every sufficiently large n and every v : Site n, summing 2 ((|L| m + 80 β) / ((1/10^10)/4))^80 over highPencil v (10^60) gives at most 1/10000.

Both statements expand m = 1001/(1000 n), β = n^(-1/10) inline. The low bound uses (3/4)^10 ≤ 1/10. For the high bound the per-line numerator is handled by the larger of |L| m and 80 β. The geometric term uses the fourth-power tail. The β term tends to zero by the identity n² β^80 = n^(-6).

GeoTracks.lean compiled, providing geo_track_at, geo_bucket_transfer, geo_high_transfer, geo_low_share, geo_high_pair and geo_ne_tracks to relate global and per-pivot line guard sets.

GeoScore.lean compiled. score n is the maximum of minimumDet S over n-element subsets of Fin n × Fin n, with the empty triangle case valued at zero. lt_score_iff characterizes this bound for n ≥ 3. safe_of_before removes ordering from a determinant bound. score_consequences takes ∀ B, ∀ᶠ n in atTop, ∃ S : Finset (Site n), n ≤ S.card ∧ Safe B S, yielding Tendsto score atTop atTop and Set.Finite {n : ℕ | score n = B} for every B. It is a logical reduction and does not establish its own premise.

GeoDebit → GeoGuard → GeoGuardSum → GeoBoard compiled against the local Deleted, Tilt, Joint and MomLine modules. Plan.debit_joint applies Plan.tilted to the deleted-line factors with at most 2000 sites plus one pivot. Plan.debit_loss applies the fixed moment and detects a threshold breach using Plan.detect. Plan.line_loss combines the two local union bounds, conditional on the pair charge for a deleted line. Board.line_loss discharges that charge via Board.joint_line. It proves the total loss at a pivot from all low and high line guard events is at most 2/10000, for any Average of the board scan with the displayed parameters and Board.lineRoom n. The latter holds eventually by Board.eventually_lineRoom. Other causes of rejection are handled separately.

An imported audit with Lean 4.19.0 (6caaee842e94) checked #print axioms for 21 entry points including Board.line_loss, Board.eventually_lineRoom, pCharge_dual and score_consequences. All depended only on subsets of propext, Classical.choice and Quot.sound. This audit used already compiled local modules. The full clean rebuild and replay are recorded in [audit.txt](audit.txt).
