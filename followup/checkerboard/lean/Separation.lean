import Packing

open Set
namespace Board.Grid
noncomputable section

variable {n : ℕ} {e : ℤ}

theorem single_mass {M : ℝ} (hm : 0 ≤ M) (q : Site n e) :
    M • inc q ∈ projection n e '' masses n e M := by
  classical
  refine ⟨fun p => if p=q then M else 0, ⟨?_,?_⟩,?_⟩
  · intro p
    dsimp only
    split <;> simp [hm]
  · simp
  change (∑ p : Site n e, (if p=q then M else 0) • inc p) = _
  simp [ite_smul]

theorem total_units (n : ℕ) (e : ℤ) :
    (2:ℝ) • (∑ r, ∑ k ∈ levels n e r, unitLine r k) ∈ Iic limitLoads := by
  intro r k
  simp only [Pi.smul_apply, Finset.sum_apply,unitLine,smul_eq_mul,limitLoads]
  rw [Finset.sum_eq_single r]
  · simp only [if_true,Finset.sum_ite_eq']
    split <;> norm_num
  · intro i _ hi
    simp [hi]
  · simp

theorem separator_price {F : Loads →L[ℝ] ℝ} {a : ℝ}
    (h : ∀ v ∈ Iic limitLoads, F v < a) (r : Fin 4) (k : ℤ) : 0 ≤ F (unitLine r k) := by
  have hp : 0 < a := by
    have z := h 0 (fun _ _ => (by norm_num : (0:ℝ) ≤ 2))
    rwa [map_zero] at z
  by_contra! hn
  let b := a/F (unitLine r k)
  have hb : b < 0 := div_neg_of_pos_of_neg hp hn
  have hv : b • unitLine r k ∈ Iic limitLoads := by
    intro i j
    simp only [Pi.smul_apply,smul_eq_mul,unitLine,limitLoads]
    split_ifs <;> linarith
  have z := h _ hv
  rw [map_smul,smul_eq_mul,show b*F (unitLine r k)=a from div_mul_cancel₀ _ hn.ne] at z
  exact lt_irrefl a z

theorem cheaper_cover {M : ℝ} (hm : 0 < M) (bad : M ∉ values n e) :
    ∃ p : Fin 4 → ℤ → ℝ, GridCover n e p ∧ invoice n e p < M := by
  obtain ⟨F,a,b,ha,hab,hb⟩ := geometric_hahn_banach_closed_compact
    (convex_Iic limitLoads) isClosed_Iic
    ((masses_convex n e M).linear_image (projection n e))
    (admissible_compact n e M) (disjoint_of_failure bad)
  have hpos : 0 < a := by
    have z := ha 0 (fun _ _ => (by norm_num : (0:ℝ) ≤ 2))
    rwa [map_zero] at z
  let p := fun (r : Fin 4) (k : ℤ) => M*F (unitLine r k)/a
  refine ⟨p,⟨fun r k => div_nonneg (mul_nonneg hm.le (separator_price ha r k)) hpos.le,?_⟩,?_⟩
  · intro q
    rw [← cost_sum _ _ q.val]
    have h := hb _ (single_mass hm.le q)
    rw [map_smul,smul_eq_mul,inc,map_sum] at h
    unfold p
    rw [← Finset.sum_div,← Finset.mul_sum,le_div_iff₀ hpos,one_mul]
    exact (hab.trans h).le
  · have sum := ha _ (total_units n e)
    rw [map_smul,smul_eq_mul] at sum
    simp_rw [map_sum] at sum
    unfold invoice p
    simp_rw [← Finset.sum_div,← Finset.mul_sum]
    rw [← mul_div_assoc,div_lt_iff₀ hpos]
    linarith only [mul_lt_mul_of_pos_left sum hm]

theorem finite_duality {M : ℝ} (hm : 0 < M) :
    M ∈ values n e ↔ (∀ p, GridCover n e p → M ≤ invoice n e p) := by
  constructor
  · rintro ⟨w,hw,rfl⟩ _ hp
    exact weak_dual hp hw
  intro h
  by_contra bad
  obtain ⟨p,hp,low⟩ := cheaper_cover hm bad
  exact not_lt_of_ge (h p hp) low

#print axioms Board.Grid.finite_duality
end
end Board.Grid
