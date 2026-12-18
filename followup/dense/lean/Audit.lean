import Dense
open Finset

-- The following six typechecks use no project-defined predicates in their statements.
-- Finite construction with the full point formula, integer determinant and pair sum.
example (P q : ℕ) (hp : P.Prime) (hq : 0 < q) (h : 4*q < P) :
    let X := (range P).filter fun x => q+1 ≤ q*x%P ∧ q*x%P ≤ (P-1)/2
    let S := (X ×ˢ Icc 1 q).image fun i =>
      (P*i.1 + q*i.2, P*(i.1^2%P) + i.2^2)
    (∀ a ∈ S, a.1 < P^2 + q^2 ∧ a.2 < P^2 + q^2) ∧
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      ((b.1:ℤ)-a.1)*((c.2:ℤ)-a.2) - ((b.2:ℤ)-a.2)*((c.1:ℤ)-a.1) ≠ 0) ∧
    S.card = q * ((P-1)/2-q) ∧
    S.card * ((∑ s ∈ Icc 1 q, (Nat.gcd q s : ℝ)) / q - 1) / 4 ≤
      (∑ a ∈ S, ∑ b ∈ S, (↑(max (Nat.dist a.1 b.1) (Nat.dist a.2 b.2) /
        Nat.gcd (Nat.dist a.1 b.1) (Nat.dist a.2 b.2)) : ℝ)⁻¹) / 2 :=
  Dense.construction P q hp hq h

-- The exact negation of a uniform logarithmic bound at fixed positive density.
example :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
      (∀ a ∈ S, a.1 < n ∧ a.2 < n) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
        ((b.1:ℤ)-a.1)*((c.2:ℤ)-a.2) - ((b.2:ℤ)-a.2)*((c.1:ℤ)-a.1) ≠ 0) →
      N ≤ S.card → S.card ≤ n → n ≤ 65*S.card →
      (∑ a ∈ S, ∑ b ∈ S, (↑(max (Nat.dist a.1 b.1) (Nat.dist a.2 b.2) /
        Nat.gcd (Nat.dist a.1 b.1) (Nat.dist a.2 b.2)) : ℝ)⁻¹) / 2 ≤
        C * S.card * Real.log S.card :=
  Dense.dense_log_false

-- Every sufficiently large prescribed side and every fixed real power.
example (A C : ℝ) (hc : 0 ≤ C) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (ℕ × ℕ),
      (∀ a ∈ S, a.1 < n ∧ a.2 < n) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
        ((b.1:ℤ)-a.1)*((c.2:ℤ)-a.2) - ((b.2:ℤ)-a.2)*((c.1:ℤ)-a.1) ≠ 0) ∧
      S.card ≤ n ∧ n ≤ 260*S.card ∧
      ∀ m : ℕ, S.card ≤ m → m ≤ n →
      C * n * (Real.log m)^A <
        (∑ a ∈ S, ∑ b ∈ S, (↑(max (Nat.dist a.1 b.1) (Nat.dist a.2 b.2) /
          Nat.gcd (Nat.dist a.1 b.1) (Nat.dist a.2 b.2)) : ℝ)⁻¹) / 2 :=
  Dense.all_large_boards A C hc

#print Dense.xs
#print Dense.pt
#print Dense.pts
#print Dense.det
#print Dense.Cap
#print Dense.InBoard
#print Dense.height
#print Dense.weight
#print Dense.energy
#print Dense.R
#check Dense.construction
#check Dense.energy_unordered
#check Dense.row_height
#check Dense.vertex_lower
#check Dense.R_totient
#check Dense.R_step_exact
#check Dense.explicit_examples
#check Dense.arbitrary_log_power
#check Dense.no_fixed_log_power
#check Dense.no_board_log_power
#check Dense.dense_log_false
#check Dense.all_large_boards

-- One H works for all m, with the count of unordered pairs spelled out.
example (A C : ℝ) (hc : 0 ≤ C) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (ℕ × ℕ),
      (∀ a ∈ S, a.1 < n ∧ a.2 < n) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
        ((b.1:ℤ)-a.1)*((c.2:ℤ)-a.2) - ((b.2:ℤ)-a.2)*((c.1:ℤ)-a.1) ≠ 0) ∧
      S.card ≤ n ∧ n ≤ 260*S.card ∧
      ∃ H : ℕ, 1 ≤ H ∧ H ≤ n ∧ ∀ m : ℕ, S.card ≤ m → m ≤ n →
        C*n*(Real.log m)^A <
          (∑ a ∈ S, ∑ b ∈ S, (↑(max (Nat.dist a.1 b.1) (Nat.dist a.2 b.2) /
            Nat.gcd (Nat.dist a.1 b.1) (Nat.dist a.2 b.2)) : ℝ)⁻¹) / 2 ∧
        C*n*H*(Real.log m)^A <
          ((S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧
            max (Nat.dist z.1.1 z.2.1) (Nat.dist z.1.2 z.2.2) /
            Nat.gcd (Nat.dist z.1.1 z.2.1) (Nat.dist z.1.2 z.2.2) ≤ H).card / (2:ℝ) :=
  Dense.all_large_boards_both A C hc

-- Both proposed normalizations, with no custom predicates.
example :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
      (∀ a ∈ S, a.1 < n ∧ a.2 < n) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
        ((b.1:ℤ)-a.1)*((c.2:ℤ)-a.2) - ((b.2:ℤ)-a.2)*((c.1:ℤ)-a.1) ≠ 0) →
      N ≤ S.card → S.card ≤ n → n ≤ 65*S.card →
      ∀ H : ℕ, 1 ≤ H → H ≤ n →
        ((S ×ˢ S).filter fun z => z.1 ≠ z.2 ∧
          max (Nat.dist z.1.1 z.2.1) (Nat.dist z.1.2 z.2.2) /
          Nat.gcd (Nat.dist z.1.1 z.2.1) (Nat.dist z.1.2 z.2.2) ≤ H).card / (2:ℝ) ≤
          C * ((S.card:ℝ)^2 / n) * H :=
  Dense.conjecture52_height_false

example :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ (n : ℕ) (S : Finset (ℕ × ℕ)),
      (∀ a ∈ S, a.1 < n ∧ a.2 < n) →
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
        ((b.1:ℤ)-a.1)*((c.2:ℤ)-a.2) - ((b.2:ℤ)-a.2)*((c.1:ℤ)-a.1) ≠ 0) →
      N ≤ S.card → S.card ≤ n → n ≤ 65*S.card →
      (∑ a ∈ S, ∑ b ∈ S, (↑(max (Nat.dist a.1 b.1) (Nat.dist a.2 b.2) /
        Nat.gcd (Nat.dist a.1 b.1) (Nat.dist a.2 b.2)) : ℝ)⁻¹) / 2 ≤
        C * ((S.card:ℝ)^2 / n) * Real.log S.card :=
  Dense.conjecture52_energy_false

#print Dense.shortPairs
#print Dense.heightCount
#check Dense.heightCount_unordered
#check Dense.energy_abel
#check Dense.energy_le_of_counts
#check Dense.all_large_boards_both
#check Dense.arbitrarily_large_both
#check Dense.normalized_both
#check Dense.no_normalized_height_power
#check Dense.no_normalized_energy_power
#check Dense.conjecture52_height_false
#check Dense.conjecture52_energy_false

#print axioms Dense.residue_inj
#print axioms Dense.xs_card
#print axioms Dense.pt_inj
#print axioms Dense.pts_card
#print axioms Dense.pts_inBoard
#print axioms Dense.size_bounds
#print axioms Dense.Geo.cast_ne
#print axioms Dense.Geo.sum_ne
#print axioms Dense.Geo.parabola
#print axioms Dense.Geo.two_levels
#print axioms Dense.Geo.one_level
#print axioms Dense.Geo.repeated_level
#print axioms Dense.Geo.distinct_levels
#print axioms Dense.Geo.cyclic
#print axioms Dense.pts_cap
#print axioms Dense.row_height
#print axioms Dense.sum_gcd_shift
#print axioms Dense.inverse_slope
#print axioms Dense.row_diagonal
#print axioms Dense.row_lower
#print axioms Dense.gcd_totient_sum
#print axioms Dense.count_dividing
#print axioms Dense.divisors_step
#print axioms Dense.R_totient
#print axioms Dense.R_step_exact
#print axioms Dense.R_step
#print axioms Dense.weight_symm
#print axioms Dense.energy_unordered
#print axioms Dense.vertex_lower
#print axioms Dense.energy_lower
#print axioms Dense.construction
#print axioms Dense.scales
#print axioms Dense.board_prime
#print axioms Dense.log_board
#print axioms Dense.growth
#print axioms Dense.compare_energy
#print axioms Dense.explicit_examples
#print axioms Dense.last_fit
#print axioms Dense.R_multiple
#print axioms Dense.fill_multiple
#print axioms Dense.budget_ge
#print axioms Dense.budget_log
#print axioms Dense.all_large_boards
#print axioms Dense.arbitrary_log_power
#print axioms Dense.no_fixed_log_power
#print axioms Dense.no_board_log_power
#print axioms Dense.dense_log_false
#print axioms Dense.hit_sum
#print axioms Dense.height_symm
#print axioms Dense.heightCount_unordered
#print axioms Dense.height_pos
#print axioms Dense.height_le
#print axioms Dense.pair_abel
#print axioms Dense.energy_abel
#print axioms Dense.reciprocal_tail
#print axioms Dense.energy_le_of_counts
#print axioms Dense.exists_height
#print axioms Dense.joint_transfer
#print axioms Dense.all_large_boards_both
#print axioms Dense.arbitrarily_large_both
#print axioms Dense.normalized_both
#print axioms Dense.no_normalized_height_power
#print axioms Dense.no_normalized_energy_power
#print axioms Dense.conjecture52_height_false
#print axioms Dense.conjecture52_energy_false
