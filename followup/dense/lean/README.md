# Dense lattice caps with many short secants and large energy

This Lean 4.19.0 package proves deterministic counterexamples to both bounds in Conjecture 5.2 of rStation paper 113, Section 5.2. Both bounds still fail after multiplication by any fixed power of the logarithm.

**Contributions.** Alswek directed and organized the project. OpenAI Codex carried out the mathematical research, developed the arguments, and wrote the Lean proofs, verification scripts and documentation.

## Results

Let S be a set of k points of the integer board [0,n)² with no three collinear. For a pair of distinct points with absolute coordinate differences a and b, the height of the primitive direction is max(a,b)/gcd(a,b). Write A_S(H) for the number of unordered pairs with primitive height at most the positive integer H. The energy E(S) is the sum of reciprocal heights over unordered pairs. Because S has no collinear triple, each secant occurs once. All logarithms are natural.

### Joint results

* **Every sufficiently large prescribed side.** For every real exponent A and every C ≥ 0, `Dense.all_large_boards_both` gives a threshold N. On each board of side n ≥ N there are a cap S and an integer 1 ≤ H ≤ n with k ≤ n ≤ 260k. The same S and H satisfy, simultaneously for every integer k ≤ m ≤ n,

      E(S) > C n (log m)^A,
      A_S(H) > C n H (log m)^A.

* **Arbitrarily large sizes.** `Dense.arbitrarily_large_both` gives the same simultaneous inequalities for arbitrarily large k with k ≤ n ≤ 65k.
* **The proposed normalizations.** For any real A and every C ≥ 0, `Dense.normalized_both` gives arbitrarily large examples with k ≤ n ≤ 65k satisfying

      E(S) > C (k²/n) (log k)^(A+1),
      A_S(H) > C (k²/n) H (log k)^A.

  Thus A = 0 gives the two original failures on the same example. The direct negations are `Dense.conjecture52_height_false` and `Dense.conjecture52_energy_false`. Each rules out a nonnegative constant and an eventual size threshold, even with the indicated fixed density restriction. `Dense.no_normalized_height_power` and `Dense.no_normalized_energy_power` state the corresponding failures at every fixed real logarithmic exponent.

### Construction and energy results

* **Finite construction.** For every prime P and positive integer q with 4q < P, `Dense.construction` proves board containment for n = P² + q², absence of collinear triples, exact cardinality k = q((P−1)/2−q), and
  `E(S) ≥ k(R(q)−1)/4`, where `R(q) = (1/q) ∑_{s=1}^q gcd(q,s)`.
* **Arbitrarily large examples.** Given any real A, any C ≥ 0 and any N, `Dense.explicit_examples` supplies P, q and a set S from the finite construction with N ≤ k ≤ n ≤ 65k. For every integer m with k ≤ m ≤ n the same set satisfies `E(S) > C n (log m)^A`.
* **Direct negations.** `Dense.dense_log_false` rules out a uniform eventual upper bound C k log k already on k ≤ n ≤ 65k. `Dense.no_fixed_log_power` and `Dense.no_board_log_power` rule out C k (log k)^A and C n (log n)^A for each fixed real A. `Dense.arbitrary_log_power` gives simultaneous witnesses for the two normalizations.
* **Every sufficiently large board.** For any fixed A and C ≥ 0, `Dense.all_large_boards` gives a threshold N such that for each prescribed n ≥ N there is a cap with k ≤ n ≤ 260k and `E(S) > C n (log m)^A` for all integers m between k and n.

The constants 65 and 260 are sufficient density bounds. The formal height result chooses one H. It makes no claim of simultaneous lower bounds at all heights, a sharp exponential rate, optimal density, maximality or complete secant coverage.

## Finite construction and proof

Choose all x in [0,P) satisfying q + 1 ≤ (qx mod P) ≤ (P−1)/2. For each such x and each 1 ≤ t ≤ q take

    F(x,t) = (P x + q t, P (x² mod P) + t²).

The definitions are in `DenseBase.lean`. Both coordinates are natural numbers. Differences for the determinant are computed in the integers. The coordinate gaps for the height use `Nat.dist`. The implementation of energy is half the ordered double sum, with zero diagonal. `Dense.energy_unordered` proves equality to a sum with one lexicographic orientation for every unordered pair.

1. `DenseCount.lean` proves that multiplication by q permutes the residues modulo P, recovers t and x from the first coordinate, and proves the board and cardinality bounds.
2. `DenseGeoResidue.lean` and `DenseGeo.lean` prove noncollinearity. Three distinct levels t give a scaled parabola modulo P. Three equal levels reduce to the center parabola. With two equal levels the resulting congruence would equate t+u ≤ 2q to the sum of two chosen residues in [2q+2,P−1].
3. `DenseHeight.lean` proves that the height at one center is max(q,t+u)/gcd(q,t+u) when t ≠ u. Translating a complete residue system preserves the gcd sum. Removing the diagonal costs at most one unit of the normalized sum. `DenseEnergy.lean` deduces the reciprocal-height sum at every vertex is at least (R(q)−1)/2 and sums this bound over all vertices.

## Growth and choice of side

`DenseGcdDivisors.lean` and `DenseGcd.lean` prove

    R(q) = ∑_{d | q} φ(d)/d,
    R(qp) = (2−1/p) R(q)     for prime p not dividing positive q.

`DensePrimes.lean` applies Bertrand's postulate in each interval (2^i,2^(i+1)] for i from 0 through r−1. The resulting product Q satisfies 2^r ≤ Q ≤ 2^(r²) and R(Q) ≥ (3/2)^r. The board prime P is chosen in (4q,8q]. Taking q = Q already gives arbitrarily large examples.

For a prescribed n choose the largest r with 65·(2^(r²))² ≤ n, then take the largest positive multiple q of Q with 65q² ≤ n. All divisors of Q still contribute to R(q). The next multiple is at most 2q, so n ≤ 260q² ≤ 260k. The chosen board fits because P² + q² ≤ 65q². For large r the upper bound on n gives log n ≤ 264r². Exponential growth in r beats every fixed polynomial in r. The passage to real powers uses an integer exponent at least A once the logarithm is at least one.

These steps are in `DenseGrowth.lean`, `DenseExamples.lean`, `DenseFill.lean` and `DenseAllBoards.lean`. The entry point is `Dense.lean`.

## From energy to counts

`DenseAbel.lean` defines `Dense.shortPairs` as the set of ordered pairs of distinct endpoints of primitive height at most H. `Dense.heightCount` is its cardinality divided by two in the reals. `Dense.heightCount_unordered` proves equality to the cardinality given by one lexicographic orientation. Distinct points on the board have integral height between 1 and n.

For a fixed pair of height h, sum 1/j − 1/(j+1) from j = h to n−1 and add 1/n. Interchanging the two finite sums proves `Dense.energy_abel`,

    E(S) = A_S(n)/n + ∑_{1 ≤ j < n} A_S(j)/(j(j+1)).

The bound A_S(j) ≤ Dj at every integer 1 ≤ j ≤ n implies E(S) ≤ D(1 + log n). The logarithmic estimate follows by comparing each 1/(j+1) with log(j+1) − log j.

`DenseBoth.lean` applies this implication with d = ⌈A⌉₊ and D = C n (log n)^d. For sufficiently large n, log k ≥ 1, so D dominates C n (log m)^A throughout the interval from k to n, including for negative A. The energy theorem at exponent d+1 and coefficient 2C gives E(S) > D(1 + log n). Hence some H has A_S(H) > DH. The choice of H precedes the choice of m. In `Dense.lean`, the elementary inequality k²/n ≤ n recovers the exact normalizations.

## Offline verification

Use Python 3.10 or newer, Lean 4.19.0 and matching prebuilt Mathlib v4.19.0 with its dependencies. From a Mathlib checkout with that toolchain and the required libraries already built, run

```sh
lake env python -B -X utf8 /absolute/path/to/dense_lean/verify.py
```

Alternatively set `DENSE_EXTERNAL=1`, point `DENSE_LEAN` at the Lean executable, and set `LEAN_PATH` to the built library directories. Then run `python -B -X utf8 verify.py`. Set `DENSE_JOBS=1` for a serial build. The default is three workers. The verifier uses a temporary directory under the unpacked folder and needs write access there. No downloads are performed. The original Windows workspace has an optional offline fallback in `prepare.py` for a partial Mathlib cache. It links existing object files for reading and builds missing dependencies from installed sources under `work/lib`. External mode bypasses this fallback.

The verifier rebuilds all 16 local proof modules. `Audit.lean` independently typechecks six statements with the project definitions expanded, prints the definitions and main signatures, and invokes `#print axioms` for all 65 named lemmas and theorems. `Replay.lean` imports library dependencies at trust level zero, rejects local axioms and sends local kernel declarations through `Lean.Environment.replay`. It counts skipped unsafe or partial compiler auxiliaries separately. It checks all 65 targets again and allows only `propext`, `Classical.choice` and `Quot.sound` as axiom dependencies.

See `audit.txt` for the original run. The two success messages begin with `PASS kernel replay` and `PASS clean verification 16 modules`. The archive contains the source, audit tools, record and `SHA256SUMS`. It contains no compiled objects.
