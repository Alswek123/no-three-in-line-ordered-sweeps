# Two-label Heilbronn construction, continuous lower bound with exponent 17/1494

Lean 4.19.0, Mathlib v4.19.0. This supplement follows the snapshot of twolabel26/Manuscript.md with SHA-256 ADA5302F8456C33566153C8C8441267CB7A80EE1EF467F4BBB1ADF69F0081168. Alswek directed and organized the research. OpenAI Codex developed the arguments, wrote the Lean code and prepared the verification materials.

## Main theorem

`Heal.Split.Closing.unit_square` is the end-to-end statement. It has no hypothesis. For some absolute K > 0 and every sufficiently large natural n there exists a set of exactly n points in [0,1)² such that every three pairwise distinct members have area at least

    K n^(-2 + 17/1494) / (log n)^(19/1494).

The expression in the Lean statement uses natural logarithms, real powers, and half the absolute value of the coordinate determinant. The theorem `Closing.heilbronn` states the same result via `Select.Config`. `Closing.equation16` proves the two bounds simultaneously for the concrete finite sampler at every sufficiently large prime congruent to 1 modulo 3. `Closing.moment_supply` provides the corresponding weighted distribution. The construction gives an existence theorem. The files provide neither a computationally useful numerical value of the constant nor a practical generator for the points.

For a short review start with the following locations in `SplitProof.lean`. The theorem statements also appear in `audit.txt` with their axiom reports.

| Line | Declaration | What to check |
| --- | --- | --- |
| 18312 | `Closing.unit_square` | Area and cardinality, with the square and determinant written out |
| 18296 | `Closing.equation16` | Both expectations for a single scheme, with constants uniform in the prime |
| 18250 | `Closing.heilbronn` | Final implication from the zero-sum estimate |
| 18214 | `Closing.zero_total` | Average over the prime menus after averaging the shared blocks |
| 16863 | `Random.joint_active` | Complementary short-normal estimate for every choice of the primes |
| 9017 | `Progression.interval` | Elementary progression-prime input |

The formal proof follows a variant of the manuscript. It uses finite slopes, a special affine chart for the auxiliary cap, a restricted family of local matrices, and disjoint prime menus. For each large progression prime it selects one common scheme for which the two inequalities hold over the remaining finite sampler. The public statement needs only the existence of the final point sets. The half-open square here lies in the manuscript's closed square.

The final section starts at ZMenu and extends the first 16,956 lines of the prior active-multiplier package. The complete combined module contains **1,216 named lemmas and theorems**. Earlier conditional reductions remain in the source. Their required inputs along the path to the final theorem are proved here. For the progression primes, a direct elementary interval proof with a larger constant replaces the unused sharper dyadic interval assumption. No prime supply assumption appears in the main result.

## Zero-sum short normals

The Closing section proves the local digit kernel bounds in both cases. `fixed_local` uses Bézout and a prime divisibility average. `changed_count` recovers the block from two digits, one residue and the local kernel relation when the singleton coefficient is invertible. `panel_estimate` conditions on the entire tuple of primes first. The resulting upper bounds factor by individual primes, even though the input vectors depend on other primes.

`ticket_bound`, `price_total` and `burden_total` control the four label patterns and the weighted sum over all relevant normals. `zero_total` bounds the mean over the full tuple of primes and the independent transformation blocks. `zero_supply` selects a tuple. The block choice is then shared by both short-normal contributions. The proof notes describe the estimates in more detail.

## Nonzero-sum short normals

`Heal.Split.Act.equation26` proves the nonzero-sum CRT count for each source. `Heal.Split.Random.joint_active` proves the required weighted estimate over an explicit finite family of determinant-one transformations, uniformly in the initial choice of primes. It uses the lattice-plane estimates and finite recovery counts of `Random.local_active`. `Random.choose_turn` minimizes the combined cost.

## Earlier exceptional contribution

`Heal.Split.Ex.exceptional_bound` controls the entire residual exceptional contribution in `Large.incidence` for **every scheme**. `Ex.ex_count` proves the fixed-plane residue count of (32) by a finite encoding with two scalar CRT moduli. `Ex.sigma_large` uses the first flat prime to absorb the last-test cost for nonzero coefficient sum. At zero sum, `factor_count` uses a divisor argument for projected collinearity.

## Earlier normal reduction

Under Heal.Split.Large the following statements hold for every concrete scheme.

* `covered_total` bounds the full large-normal contribution with distinct residues or a transverse equal pair. It uses the rank average, the local kernel sizes, the orbit bound and the count in annuli.
* `all_same`, `equation29`, `fixed_labels`, `variable_labels` and `price_changed` give the deterministic restrictions and last-test weights for short normals. In particular a contributing regular zero-sum normal with constant labels has height greater than 60 r² m.
* `equation33`, `step_price`, `reciprocal` and `aligned_bound` bound the entire exceptional zero-sum contribution from identical sources. A two-parameter reciprocal sum replaces the dyadic summation in the manuscript.
* `collect` and `singular` reduce the rest of the estimate to one finite sum, `incidence`. The implication `from_normals` gives the target for all sufficiently large n under the single hypothesis `NormalSupply`.

The term containing feeB is discharged by Ex.exceptional_bound.

## Earlier divisor and singular rank results

* `Heal.Split.DivMean.divisor_estimate` proves the needed divisor average for **every fixed scheme**, including every permitted shared code. `DivMean.first_contribution` gives the bound for the entire nonzero determinant part of the second expectation in (16). The proof varies two digits at one position. It requires no distributional assumption on the shared transformations.
* `DivMean.singular_rank` proves the log-weighted singular rank estimate of Section 6 for every fixed scheme. It bounds the sum of D₂ over admissible, refined source triples with signed determinant zero, including a factor of log r.
* `Heal.Split.Progression.equation7` proves the auxiliary prime probability estimate for a variant with seven disjoint finite menus in the same numerical ranges. Each menu is sampled uniformly. The estimate is for a specified nonzero integer of size at most r^k. `params_uniform` proves that every tuple of these choices gives the parameters needed by the construction.
* `DivMean.from_singular` proves the implication from `DivMean.SingularSupply` to the existence of K > 0 such that for every sufficiently large integer n, exactly n distinct points in [0,1)² can be chosen with all triangles on distinct points having area at least

      K n^(−2 + 17/1494) / (log n)^(19/1494).

The implication from the earlier singular bound is retained. The theorem `Large.singular` reduces that premise to `Large.NormalCost` for the same scheme.

## Earlier sampling results

* `Heal.Split.Progression.interval` proves that for every real X ≥ 3 the interval [X,(exp(40)+1)X] contains a prime congruent to 1 modulo 3. The proof uses elementary finite sums. `Progression.from_means` uses this interval in place of the earlier dyadic prime hypothesis. No prime distribution input is needed in this step.
* `Heal.Split.Sample.ready` proves existence of all the data of a `Scheme` for every sufficiently large prime r in the progression. These include all eight source primes, the code and alphabet, a prime r³⁴ < q ≤ 2r³⁴ coprime to h with L < q, and a nonsquare modulo q.
* `Sample.Scheme.moments16` proves the **first inequality in (16)** and an **exact identity for the second expectation**. In this version the 20 slopes take values on a uniform mesh and the auxiliary graph uses a uniform special affine chart. The theorem works for each individual scheme with no randomization of the source primes or code. The lower constant is the reciprocal of `Sample.debit`.
* `Sample.equation14`, `price_last` and `digit_saving` bound the last-test probabilities, including the effect of shared keys. `Sample.graph_free` proves the cap property. The normalized auxiliary probability W is at most 4 for three distinct residues, 2q for at least two distinct residues and q² in general.
* `Sample.Scheme.normalized` proves the probability formula for the concrete sampler. `Sample.Scheme.nonzero_cost` combines it with the fixed determinant estimates. Theorem `split_bound` separates the remaining two costs.

## Counting and finite construction

The geometric part is under `Heal.Split.Count` in `SplitProof.lean`. It contains the following results.

* `proposition7` proves the full fixed determinant estimate for integer matrices and real Euclidean column radii A ≥ B ≥ C ≥ 1 with integer 1 ≤ |t| ≤ B. The explicit upper bound is 1135296 (ABC)² σ₋₁(|t|). The finite set is specified by `mem_matrices`.
* `Minima.product` proves a max-norm successive minima bound with constant 27 by a coset argument. The change of basis is integral and injective. `regular` proves its lattice hypotheses for the CRT row lattice when the first source column is nonzero at each prime.
* `lattice_count` proves |T| I² ≤ C₀ R⁶ σ₋₁(|t|) for fixed nonzero determinant, row height at most R and |t| h ≤ R. Here I is the lattice index and C₀ = 1135296 · 6² · 26244⁷. `nonzero_branch` applies it to the actual source orbit in the integer box under Lh ≤ 4N. `nonzero_normalized` incorporates the orbit denominator. This intermediate counting result uses no mean divisor estimate.
* `equation21` proves the singular kernel conditions for distinct primitive columns, including uniqueness up to sign and height at most 8N². `singular_plain` and `singular_count` count matrices at a fixed primitive normal. `equation22_count` and `equal_count` combine those bounds with the orbit size. The latter gives the q³ saving for a transverse equality of residues. `three_same` and `exceptional_large` treat the alternatives for this equality test.

The finite construction is `Heal.Split.two_label` in `SplitProof.lean`. For every prime r ≥ 160000 with r ≡ 1 modulo 3 it supplies a coordinate set S of size at least (r−1)/90, seven distinct ordinary primes in explicit constant-factor ranges, and nonempty shared code data. It uses the exact side m = ⌈(r¹⁶ log r)^(1/17)⌉, F = m¹⁷, and the product alphabet S × S. For every allowed choice of the shared transformations the package proves the following.

* The source map modulo h is injective. The full source set has |S|²F elements. At least F/40⁷ digit vectors per label give admissible sources.
* The determinant window is equivalent to a repetition in each coordinate. Any small integer determinant obtained from the common determinant-one orbit equals the signed sum t_S, with r² dividing t_S if the x values are all equal.
* Over all ordered triples sampled independently with replacement, the mean of D₂ times the refined event and the admissibility indicator is at most C/r². Requiring at least one constant coordinate further lowers this to C/(r² log r). Here C = 23041⁷·8554².

The archive covers Lemmas 2, 3 and 4 of the stated draft for the parameter choices in `Proof.md`. It includes the earlier unequal-width estimate. The following additional declarations are all under Heal.Split.

* `Shell.lemma6` proves the deterministic exclusion for a common key in Lemma 6. It uses the 17 source digits, the three integer entries, a single common color and the short-offset rejection test.
* `Action.source_law` specializes the finite orbit average in (17). The cap probability and the final-test probability for each source assignment are inputs to this identity.
* `Action.equation18` proves the lattice index, the containment of hℤ³ and the orbit lower bound with constant 4⁻⁸. `Action.lattice_rows` verifies row membership. `Action.restrict_orbit` derives the refined determinant test for a compatible small lift.
* `Project.projected_scale` gives the deterministic area bound for three eligible integer columns that satisfy determinant exclusion. `Project.log_powers` checks the population scale to the seventeenth power.

## Reproduce

Provide a built Mathlib v4.19.0 checkout and Lean 4.19.0. From that checkout use

    lake env python -X utf8 /absolute/path/to/verify.py

The verifier uses the environment's LEAN_PATH. HEAL_LEAN optionally selects the Lean executable. There is a local fallback for the author's offline Windows layout. The archive contains only source, documentation, verification scripts and the captured audit. It includes no library cache. The script never fetches dependencies. Set HEAL_TMP to an existing writable directory to choose the location of the fresh build, or let Python use the system temporary directory.

The script builds the combined proof module from source with one worker, prints the main declarations and the axioms of all named lemmas and theorems, then replays local kernel declarations on top of the Mathlib imports. The replay rejects local axioms and permits only propext, Classical.choice and Quot.sound in the transitive theorem dependencies. The audit executable is separate from the proof. Compiler-generated unsafe or partial auxiliaries are counted and skipped by the replay. `audit.txt` records this run. `SHA256SUMS` covers the payload files.
