import Simplex
import Mathlib.Topology.ContinuousMap.Weierstrass

open MeasureTheory intervalIntegral
namespace Board
noncomputable section

abbrev Obs := ℝ → ℝ
abbrev Law := Obs → ℝ
structure Positive (J : Law) : Prop where
  plus : ∀ f g : Obs, Continuous f → Continuous g →
    J (fun x => f x + g x) = J f + J g
  times : ∀ (k : ℝ) (f : Obs), Continuous f → J (fun x => k*f x) = k*J f
  mono : ∀ f g : Obs, Continuous f → Continuous g →
    (∀ x ∈ Set.Icc (-2:ℝ) 2, f x ≤ g x) → J f ≤ J g

theorem Positive.sum {J K : Law} (a : Positive J) (b : Positive K) :
    Positive (fun f => J f + K f) where
  plus f g hf hg := by rw [a.plus f g hf hg,b.plus f g hf hg]; ring
  times k f hf := by rw [a.times k f hf,b.times k f hf]; ring
  mono f g hf hg h := add_le_add (a.mono f g hf hg h) (b.mono f g hf hg h)

theorem Positive.mul {J : Law} (a : Positive J) {k : ℝ} (hk : 0 ≤ k) :
    Positive (fun f => k*J f) where
  plus f g hf hg := by rw [a.plus f g hf hg]; ring
  times k f hf := by rw [a.times k f hf]; ring
  mono f g hf hg h := mul_le_mul_of_nonneg_left (a.mono f g hf hg h) hk

def span (l h : ℝ) (f : Obs) := ∫ x in l..h, f x

theorem span_pos {l h : ℝ} (a : -2 ≤ l) (b : l ≤ h) (c : h ≤ 2) :
    Positive (span l h) where
  plus _ _ hf hg := intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  times _ _ _ := intervalIntegral.integral_const_mul _ _
  mono _ _ hf hg hs := intervalIntegral.integral_mono_on b
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    (fun x hx => hs x ⟨a.trans hx.1,hx.2.trans c⟩)

theorem polynomial_match {J K : Law} (hJ : Positive J) (hK : Positive K)
    (h : ∀ n : ℕ, J (fun x => x^n) = K (fun x => x^n)) (p : Polynomial ℝ) :
    J (fun x => p.eval x) = K (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [hJ.plus _ _ p.continuous q.continuous,hK.plus _ _ p.continuous q.continuous,hp,hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    rw [hJ.times a _ (by fun_prop),hK.times a _ (by fun_prop),h n]

theorem law_le {J K : Law} (hJ : Positive J) (hK : Positive K)
    (h : ∀ n : ℕ, J (fun x => x^n) = K (fun x => x^n))
    (limitJ : J (fun _ => 1) ≤ 2) (limitK : K (fun _ => 1) ≤ 2)
    (f : Obs) (hf : Continuous f) : J f ≤ K f := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hd : 0 < ε/4 := by positivity
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-2) 2 f hf.continuousOn _ hd
  let d : Obs := fun _ => (ε/4)*1
  have hc : Continuous d := continuous_const
  have L := hJ.mono f (fun x => p.eval x + d x) hf (p.continuous.add hc)
    (by intro x hx; have hh := (abs_lt.mp (hp x hx)).1; dsimp [d]; linarith)
  have R := hK.mono (fun x => p.eval x) (fun x => f x + d x) p.continuous (hf.add hc)
    (by intro x hx; have hh := (abs_lt.mp (hp x hx)).2; dsimp [d]; linarith)
  rw [hJ.plus _ _ p.continuous hc,polynomial_match hJ hK h p] at L
  rw [hK.plus _ _ hf hc] at R
  have dj : J d ≤ (ε/4)*2 := (hJ.times _ _ continuous_const).trans_le
    (mul_le_mul_of_nonneg_left limitJ hd.le)
  have dk : K d ≤ (ε/4)*2 := (hK.times _ _ continuous_const).trans_le
    (mul_le_mul_of_nonneg_left limitK hd.le)
  linarith

theorem law_eq {J K : Law} (hJ : Positive J) (hK : Positive K)
    (h : ∀ n : ℕ, J (fun x => x^n) = K (fun x => x^n))
    (limitK : K (fun _ => 1) ≤ 2)
    (f : Obs) (hf : Continuous f) : J f = K f := by
  have limitJ : J (fun _ => 1) ≤ 2 := by
    have hz := h 0
    simp only [pow_zero] at hz
    exact hz.trans_le limitK
  exact le_antisymm (law_le hJ hK h limitJ limitK f hf)
    (law_le hK hJ (fun n => (h n).symm) limitK limitJ f hf)

end
end Board
