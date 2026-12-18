import MaxEdge

namespace MCap
open Finset
noncomputable section

/-- Required coefficient of log n in the divisor weight. -/
def toll (k : ℕ) : ℝ := 128 * 64000^2 * (2*(k:ℝ))^4

variable {p q m n D k : ℕ}

lemma total_cost (f : Frame p n) (pk : p ≤ 2*k*m) :
    64 * (2 * Real.log n * (box p n).card) ≤ (m:ℝ)^4 * (toll k * Real.log n) := by
  have hp : (p:ℝ) ≤ 2*(k:ℝ)*m := by exact_mod_cast pk
  have hn : (1:ℝ) ≤ n := by exact_mod_cast f.npos
  have log := Real.log_nonneg hn
  have b : ((box p n).card:ℝ) ≤ 64000^2*(2*(k:ℝ)*m)^4 := by
    exact (show ((box p n).card:ℝ) ≤ 64000^2*(p:ℝ)^4 by exact_mod_cast box_card p n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 4) (by positivity))
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*Real.log n))
    (by norm_num : (0:ℝ) ≤ 64)).trans (by unfold toll; ring_nf; exact le_rfl)

/-- A finite sufficient condition. It no longer quantifies over targets or translations. -/
theorem finite_bound (h : Good p q m) (f : Frame p n) (km : k*m ≤ p) (pk : p ≤ 2*k*m)
    (div : D ∣ q) (dm : 2*D ≤ m) (big : 1536*p^7*(16*D)^4 ≤ m^8)
    (rich : toll k * Real.log n < R D) :
    k * minimum n ≤ 202*n := by
  letI : Fact p.Prime := ⟨h.prime⟩
  refine (Nat.mul_le_mul_left _ (finish_of_mass h f (exceptional p q m n) ?_)).trans
    (size_bound f km q)
  intro z hz out
  let ξ := (z.1:ZMod p)/q
  have ex : (z.1:ZMod p) = (q:ZMod p)*ξ := (mul_div_cancel₀ _ h.unit).symm
  have u := mass h f hz ex (away hz out ex) div dm big
  have mp := h.mp
  apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 64)
  exact (total_cost f pk).trans_lt ((mul_lt_mul_of_pos_left rich (by positivity)).trans_le u)

end
end MCap
