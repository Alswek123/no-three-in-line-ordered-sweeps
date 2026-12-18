# Small maximal no-three-in-line sets on every large square

A Lean 4.19.0 proof of a quantitative sublinear upper bound on the minimum size of a maximal cap in the ordinary integer grid. Research direction and organization by Alswek. OpenAI Codex developed the arguments, the Lean formalization and the accompanying text. The proof is a simplified variant of the construction in the earlier manuscript [9].

## Statements

For every real ε > 0 there exists N such that **for every n ≥ N** there is a set of fewer than εn points of {0,…,n−1}² with no three collinear, maximal under adjoining further grid points. If I(n) is the minimum size among such maximal sets, then I(n)/n tends to zero.

The quantitative result is stronger. With natural logarithms, every sufficiently large n satisfies

    I(n) ≤ n exp(−(1/2000) log n / log log n).

The full import is [MaxPowers.lean](lean/MaxPowers.lean), in namespace `MCap`. The shorter qualitative proof ends at [Maximal.lean](lean/Maximal.lean). The following results have no number-theoretic hypotheses.

* `minimum_rate` and `all_large_boards_rate` in [MaxRate.lean](lean/MaxRate.lean) are the upper bound and the existence form of the same result.
* `rate_from` gives an explicit sufficient threshold of 8000 · ((200s²)^(50s))³ for each integer s ≥ 64000. This threshold is very large.
* `minimum_log_power` in [MaxPowers.lean](lean/MaxPowers.lean) gives I(n) = o(n/(log n)^A) for every fixed real A.
* `all_large_boards` is the explicit existence statement.
* `minimum_littleO` is the Mathlib statement I(n) = o(n).
* `minimum_ratio` states the limit of the ratio at infinity.
* `eventually_small` gives k I(n) ≤ 202 n eventually for every fixed integer k ≥ 100.

The definitions appear in [MaxBoard.lean](lean/MaxBoard.lean). Points are integer pairs. Collinearity uses the ordinary determinant of the two differences in ℤ. Maximality means that adjoining any missing point of the board destroys the cap property. The minimum is `Nat.find` applied to existence of a maximal cap on the finite board. The finite field operations occur only in the proof.

The constant proved here is 1/2000. The paper's larger values, including 0.18 and the full range below (log 2)/3, remain outside this formalization. Finite counting proves existence of translations. There is no formalized running time or executable construction.

## Proof guide

1. **Cap and exceptional columns.** `MCap.finish` in `MaxBoard` bounds the cost of a maximal extension by two points per exceptional column once the other columns are covered by secants. `MaxLabels` and `MaxSlope` prove that arbitrary translations of the following form give a cap. For prime p, take 100m ≤ p and p/2 ≤ q < p. The labels satisfy

       0 ≤ t < 2m,   8m ≤ r,   2r + 16m ≤ p,   0 ≤ x < p,
       3m ≤ qx mod p < 4m.

   Set r′ = r+p when t<m and r′ = r−p otherwise. A site is

       (qt,t²) + p (A_t + (q r′, r′²) + p (x, x² mod p)).

   In a difference of two sites, remove the common power of p up to the first level at which the labels differ. The remaining direction modulo p has code t₁+t₂, r₁+r₂ or (qx₁ mod p)+(qx₂ mod p), respectively. Those three ranges are disjoint. At each site the code identifies the next differing coordinate of the other label, so equal directions for a triple are impossible.
2. **Valid and successful translations.** `MaxBox`, `MaxRay`, `MaxParallel` and `MaxHit` treat the board edges as well as the interior. A frame satisfies 1000p³ ≤ n ≤ 64000p³. There are at most 64000²p⁴ allowed translations for each t. A usable slope has numerator s = S ± 2p, with 24m ≤ S ≤ p−24m. For each allowed x, choose r₁ = ⌊S/2⌋−j and r₂ = S−r₁ for 1 ≤ j ≤ m. The resulting m² secants have direction (q,s). The sign of the lift is chosen using the half-board containing each target coordinate. A compatible target admits at least p gcd(q,|s|) successful translations for each of these parallel lines. Distinct lines have disjoint translation sets because the untranslated sites form a cap.
3. **Counting suitable labels.** For target residues (qξ,y) set ζ = ξ²−y. The slope condition is S = t+ξ+ζ/(t−ξ) modulo p. `MaxWave`, `MaxParseval`, `MaxCollision` and `MaxOrbit` give the fourth-power bound 6p³ for each nonzero frequency of the graph (ξ+x, 2ξ+x+ζ/x) when ζ≠0. The proof uses the three collision families of the modular hyperbola and its scaling symmetry. `MaxSmooth` uses the second moment of a finite set B to bound the error for its twofold convolution. If 1536p⁷ ≤ |B|⁴, any translate of B+B meets this graph in at least |B|/(4p) distinct first coordinates. `MaxRect`, `MaxMarks` and `MaxCount` choose B = {(i,dj) | 0 ≤ i < ⌊m/2⌋, 0 ≤ j < ⌊m/(2d)⌋}. Its translate in the convolution puts t in the required half of [0,2m), with S in the allowed interval and d dividing the lift. When ζ=0 the formula reduces to S=t+ξ, including at t=ξ, and the count uses a progression. When ζ≠0 the label t=ξ is excluded. For 24m ≤ ξ.val ≤ p−26m, both cases give at least m²/(64pd) usable labels with d dividing the lifted numerator, provided 2d ≤ m and 1536p⁷(16d)⁴ ≤ m⁸.
4. **Simultaneous coverage.** `MaxMass` weights the label counts by Euler's totient. For D dividing q and satisfying the preceding size conditions, the sum of the successful translation counts is at least m⁴ R(D)/64 where R(D) = ∑_{d|D} φ(d)/d. In `MaxPick` the number of translation assignments missing a target is bounded by a product, followed by a union bound over the board. `MaxEdge` charges the omitted residues to at most 50m(⌊n/p⌋+1) exceptional columns. `finite_bound` in `MaxFinite` combines these estimates.
5. **Every sufficiently large board.** `MaxRich` uses Bertrand's postulate to pick one new prime in each successive dyadic interval. This gives D ≤ 2^(r²) with R(D) ≥ (3/2)^r. `MaxParams` and `MaxAsymptotic` find the frame using Bertrand again and choose the largest r with 2^(8r²) ≤ p. Then log n ≤ 65000r². For fixed k, taking m = ⌊p/k⌋ and q = D⌊(p−1)/D⌋ satisfies all the finite hypotheses eventually. `Maximal` converts this result to the three forms of sublinearity.

## Obtaining a positive exponential constant

The quantitative argument reuses the finite estimates and changes the arithmetic parameters.

* `MaxPrimeCount` proves that there are at least r primes up to 2r² for r ≥ 8. In the central binomial coefficient at r² each maximal prime power is at most 2r². If there were fewer than r such primes, the coefficient multiplied by r² would be at most (2r²)^r ≤ 2^(r²), contradicting the elementary lower bound 4^(r²). Multiplying r distinct primes gives D ≤ (2r²)^r with R(D) ≥ (3/2)^r.
* `MaxRateParams` and `MaxRateLog` take the largest integer s such that (200s²)^(50s) ≤ p. Put r = 10s and k = 2^s. Then D ≤ (200s²)^(10s) and R(D) ≥ k⁵. The budget leaves room for the smoothing condition above. For s ≥ 64000 one has log log n ≥ log s ≥ 1 and log n ≤ 500s log s.
* `MaxRate` shows that k⁵ exceeds 128 · 64000² · (2k)⁴ · log n. The finite bound therefore gives I(n)/n ≤ 202/k. Since log(202/k) ≤ −s/4 and log n / log log n ≤ 500s, the constant 1/2000 follows.
* `MaxPowers` compares 2^s with any fixed polynomial in s. It handles real logarithmic exponents by comparison with a larger integer exponent.

[Main theorem and reproduction instructions](README.md)
