import MaxCollision

namespace MCap
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def dilate (a : Plane p) (c : ZMod p) : Plane p := (a.1*c,a.2*c⁻¹)

lemma dilate_inj {a : Plane p} (ha : a ≠ 0) : Function.Injective (dilate a) := by
  intro x y e
  by_cases h : a.1 = 0
  · have g : a.2 ≠ 0 := fun r => ha (Prod.ext h r)
    exact inv_inj.mp (mul_left_cancel₀ g (congrArg Prod.snd e))
  · exact mul_left_cancel₀ h (congrArg Prod.fst e)

lemma dilate_hat (a : Plane p) {c : ZMod p} (hc : c ≠ 0) :
    hat (nz p) hyper (dilate a c) = hat (nz p) hyper a := by
  refine sum_bij (fun x _ => c*x) ?_ ?_ ?_ ?_
  · exact fun x hx => mem_nz.mpr (mul_ne_zero hc (mem_nz.mp hx))
  · exact fun _ _ _ _ h => mul_left_cancel₀ hc h
  · intro y hy
    exact ⟨c⁻¹*y,mem_nz.mpr (mul_ne_zero (inv_ne_zero hc) (mem_nz.mp hy)),
      mul_inv_cancel_left₀ hc y⟩
  · intro x _
    simp only [wave,dilate,hyper,mul_inv_rev]
    congr 1
    ring

theorem hyper_bound {a : Plane p} (ha : a ≠ 0) : ‖hat (nz p) hyper a‖^4 ≤ 6*(p:ℝ)^3 := by
  have hp := (Fact.out : p.Prime).two_le
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  let e : ℝ := ‖hat (nz p) hyper a‖^4
  have h : (p:ℝ)/2 * e ≤ 3*(p:ℝ)^4 := by
    calc
      _ ≤ ((nz p).card:ℝ) * e := by
        apply mul_le_mul_of_nonneg_right _ (by unfold e; positivity)
        rw [card_nz,Nat.cast_sub (by omega),Nat.cast_one]
        linarith
      _ = ∑ _c ∈ nz p, e := by rw [sum_const,nsmul_eq_mul]
      _ = ∑ b ∈ (nz p).image (dilate a), ‖hat (nz p) hyper b‖^4 := by
        rw [sum_image (dilate_inj ha).injOn]
        exact sum_congr rfl (fun c hc => by rw [dilate_hat _ (mem_nz.mp hc)])
      _ ≤ ∑ b, ‖hat (nz p) hyper b‖^4 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := hyper_fourth
  change e ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)/2 by linarith)
  exact h.trans (by ring_nf; exact le_rfl)

def arc (ξ ζ x : ZMod p) : Plane p := (ξ+x,2*ξ+x+ζ*x⁻¹)

lemma arc_hat (ξ ζ : ZMod p) (a : Plane p) :
    hat (nz p) (arc ξ ζ) a =
    wave a (ξ,2*ξ) * hat (nz p) hyper (a.1+a.2,a.2*ζ) := by
  unfold hat
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  simp only [arc,wave,hyper,← charExp_add]
  congr 1
  ring

theorem arc_bound (ξ : ZMod p) {ζ : ZMod p} (hz : ζ ≠ 0) {a : Plane p} (ha : a ≠ 0) :
    ‖hat (nz p) (arc ξ ζ) a‖^4 ≤ 6*(p:ℝ)^3 := by
  rw [arc_hat,norm_mul,norm_wave,one_mul]
  apply hyper_bound
  intro h
  have e := (Prod.mk.inj h)
  have e2 : a.2 = 0 := (mul_eq_zero.mp e.2).resolve_right hz
  exact ha (Prod.ext (by simpa [e2] using e.1) e2)

end
end MCap
