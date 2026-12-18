import MaxAsymptotic

/-!
Small maximal no-three-in-line sets on every sufficiently large integer square.
All collinearity and maximality conditions in the conclusions are ordinary
integer conditions. The finite field is used only in the construction.
-/

namespace MCap
open Filter Asymptotics Topology

theorem minimum_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (minimum n:ℝ) < ε * n := by
  obtain ⟨j,hj⟩ := exists_nat_gt (202/ε)
  let k := j + 100
  have hk : 100 ≤ k := by unfold k; omega
  have pos : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have e : 202 < (k:ℝ)*ε := (div_lt_iff₀ hε).mp
    (hj.trans_le (Nat.cast_le.mpr (by unfold k; omega)))
  filter_upwards [eventually_small k hk, eventually_gt_atTop 0] with n a b
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [← mul_assoc]
  exact (show (k:ℝ)*minimum n ≤ 202*(n:ℝ) by exact_mod_cast a).trans_lt
    (mul_lt_mul_of_pos_right e (by positivity))

/-- The minimum over inclusion-maximal caps is sublinear. -/
theorem minimum_littleO :
    (fun n : ℕ => (minimum n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  apply IsLittleO.of_bound
  intro ε hε
  filter_upwards [minimum_lt hε] with n hn
  simpa only [Real.norm_natCast] using hn.le

theorem minimum_ratio :
    Tendsto (fun n : ℕ => (minimum n : ℝ) / n) atTop (𝓝 0) :=
  minimum_littleO.tendsto_div_nhds_zero

/-- Every sufficiently large board has a maximal cap of size less than εn. -/
theorem all_large_boards (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ S : Finset (ℤ × ℤ), Maximal n S ∧ (S.card:ℝ) < ε*n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (minimum_lt hε)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨S,hs,sz⟩ := minimum_spec n
  exact ⟨S,hs,by rw [sz]; exact hN n hn⟩

end MCap
