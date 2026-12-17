import BalanceSets

namespace Balance
open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {ι α : Type} [DecidableEq ι] [Fintype ι] [Fintype α]

theorem law_mix {P : Finset ι → Prop} {m : ι → ℚ} {k : ℕ} {θ : ℚ}
    (b : α → ι → ℚ) (c : α → ℚ)
    (hn : ∀ a, 0 ≤ c a) (hs : (∑ a, c a) = 1)
    (he : ∀ i, (∑ a, c a*b a i) = m i)
    (ha : ∀ a, SetLaw P (b a) k θ) : SetLaw P m k θ := by
  unfold SetLaw at ha
  choose w hw sw supp mw tw using ha
  let v := fun T => ∑ a, c a*w a T
  refine ⟨v,fun T => sum_nonneg (fun a _ => mul_nonneg (hn a) (hw a T)),?_,?_,?_,?_⟩
  · unfold v
    rw [sum_comm]
    simp_rw [← mul_sum,sw,mul_one]
    exact hs
  · intro T hv
    by_contra h
    apply hv
    apply sum_eq_zero
    intro a _
    have e : w a T = 0 := by
      by_contra hh
      exact h (supp a T hh)
    rw [e,mul_zero]
  · intro i
    unfold v
    simp_rw [sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,mw]
    exact he i
  · have e : ∀ T : Finset ι, (if T.card = k+1 then v T else 0) =
        ∑ a, c a * if T.card = k+1 then w a T else 0 := by
      intro T
      by_cases h : T.card = k+1 <;> simp [h,v]
    simp_rw [e]
    rw [sum_comm]
    simp_rw [← mul_sum,tw,← sum_mul,hs,one_mul]

/-- Mixing the normalized remainder with prescribed exceptional laws. -/
theorem restore {P : Finset ι → Prop} {m : ι → ℚ} {k : ℕ} {θ : ℚ}
    (b : α → ι → ℚ) (c : α → ℚ)
    (hn : ∀ a, 0 ≤ c a) (hs : (∑ a, c a) < 1)
    (ha : ∀ a, SetLaw P (b a) k θ)
    (hr : SetLaw P (fun i => (m i - ∑ a, c a*b a i)/(1-∑ a, c a)) k θ) :
    SetLaw P m k θ := by
  let C : Option α → ℚ := fun a => a.elim (1-∑ a, c a) c
  let B : Option α → ι → ℚ :=
    fun a => a.elim (fun i => (m i - ∑ a, c a*b a i)/(1-∑ a, c a)) b
  apply law_mix B C
  · intro a
    cases a with
    | none => exact sub_nonneg.mpr hs.le
    | some a => exact hn a
  · rw [Fintype.sum_option]
    change 1-(∑ a, c a)+(∑ a, c a) = 1
    ring
  · intro i
    rw [Fintype.sum_option]
    change (1-∑ a, c a)*((m i - ∑ a, c a*b a i)/(1-∑ a, c a))+
      (∑ a, c a*b a i) = m i
    rw [mul_div_cancel₀ _ (sub_pos.mpr hs).ne']
    ring
  · intro a
    cases a with
    | none => exact hr
    | some a => exact ha a

end Balance
