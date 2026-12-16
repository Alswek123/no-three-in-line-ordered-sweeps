import PairedTail

/-! The cubic obstruction and its application to both intervals. -/
namespace Paired
noncomputable section
open MeasureTheory

def R (t : ℝ) := 36*t^3-48*t^2+16*t-1

theorem rise {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 12/100) (h : u < v) :
    R u < R v := by
  have d : 0 < 36*(v^2+u^2+u*v)-48*(v+u)+16 := by
    nlinarith [mul_nonneg hu (hu.trans h.le)]
  have y := mul_pos (sub_pos.mpr h) d
  unfold R
  linarith only [y]

theorem root :
    ∃ t : ℝ, 8097/100000 < t ∧ t < 8098/100000 ∧ R t = 0 ∧
    ∀ v : ℝ, 0 ≤ v → v ≤ 12/100 → R v = 0 → v = t := by
  have ha : R (8097/100000) < 0 := by norm_num [R]
  have hb : 0 < R (8098/100000) := by norm_num [R]
  have hc : Continuous R := by unfold R; fun_prop
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc
    (show (8097/100000:ℝ) ≤ 8098/100000 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (R (8097/100000)) (R (8098/100000)) from
      ⟨ha.le,hb.le⟩)
  have hlo : 8097/100000 < t := lt_of_le_of_ne ht.1 (by intro k; rw [k,he] at ha; linarith)
  have hhi : t < 8098/100000 := lt_of_le_of_ne ht.2 (by intro k; rw [← k,he] at hb; linarith)
  refine ⟨t,hlo,hhi,he,?_⟩
  intro v hv hv' hv₀
  rcases lt_trichotomy v t with h|h|h
  · linarith [rise hv (show t ≤ 12/100 by linarith) h]
  · exact h
  · linarith [rise (show 0 ≤ t by linarith) hv' h]

theorem variance {a b c d t : ℝ} (ht : b-a = 2*t)
    (h₀ : (b-a)+(d-c) = 2) (h₁ : (b^2-a^2)+(d^2-c^2) = 2)
    (h₂ : (b^3-a^3)+(d^3-c^3) = 4) :
    R t = 12*t*((3/2-2*t)^2-(1/2-a-t)^2) := by
  let z := 1/2-a-t
  let w := c+(1-t)-1/2
  have ea : a = 1/2-z-t := by unfold z; ring
  have eb : b = 1/2-z+t := by linarith only [ea,ht]
  have ec : c = 1/2+w-(1-t) := by unfold w; ring
  have ed : d = 1/2+w+(1-t) := by linarith only [ht,h₀,ec]
  rw [ea,eb,ec,ed] at h₁ h₂
  have hF : (1-t)*w-t*z = 0 := by linear_combination h₁ / 4
  have hV : t*z^2+(1-t)*w^2-t*(1-t)-1/12 = 0 := by
    linear_combination h₂ / 6 - hF
  change R t = 12*t*((3/2-2*t)^2-z^2)
  unfold R
  linear_combination 12*(1-t)*hV - 12*(t*z+(1-t)*w)*hF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y : Ω → ℝ} {a b c d : ℝ}

theorem left_width (h : Law μ X Y a b c d) {τ : ℝ}
    (hτ : τ < 8098/100000) (hR : R τ = 0) : 2*τ ≤ b-a := by
  by_contra! hn
  let t := (b-a)/2
  have ht : b-a = 2*t := by unfold t; ring
  have hp : 0 < t := by linarith [h.left]
  have hs : t < τ := by linarith
  have hv : t-1 ≤ a := left_obstruction h ht (by linarith)
  obtain ⟨h₀,h₁,h₂⟩ := moments h
  have he := variance ht h₀ h₁ h₂
  have ha : a+t ≤ 1/2 := by
    by_contra! hq
    have f := mul_pos (sub_pos.mpr h.left) (show 0 < a+b-1 by linarith)
    have g := mul_pos (sub_pos.mpr h.right) (show 0 < c+d-1 by linarith [h.gap,h.right])
    linarith only [h₀,h₁,f,g]
  have hm : (1/2-a-t)^2 ≤ (3/2-2*t)^2 := by
    have m := mul_nonneg (show 0 ≤ (3/2-2*t)-(1/2-a-t) by linarith)
      (show 0 ≤ (3/2-2*t)+(1/2-a-t) by linarith)
    linarith only [m]
  have : 0 ≤ R t := by rw [he]; exact mul_nonneg (by positivity) (sub_nonneg.mpr hm)
  linarith [rise hp.le (show τ ≤ 12/100 by linarith) hs]

theorem necessary :
    ∃ τ : ℝ, 8097/100000 < τ ∧ τ < 8098/100000 ∧ R τ = 0 ∧
      ∀ a b c d : ℝ, Law μ X Y a b c d →
      (b-a)+(d-c) = 2 ∧ (b^2-a^2)+(d^2-c^2) = 2 ∧
      (b^3-a^3)+(d^3-c^3) = 4 ∧ 2*τ ≤ min (b-a) (d-c) := by
  obtain ⟨τ,h₁,h₂,h₃,_⟩ := root
  refine ⟨τ,h₁,h₂,h₃,?_⟩
  intro a b c d h
  obtain ⟨p,q,r⟩ := moments h
  exact ⟨p,q,r,le_min (left_width h h₂ h₃) (by linarith only [left_width h.reflect h₂ h₃])⟩

#print axioms Paired.necessary
end
end Paired
