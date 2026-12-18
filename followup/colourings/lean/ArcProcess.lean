import ArcLaw

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

noncomputable section

variable {Ω : Type} [Fintype Ω] (P : Law Ω)

theorem one_exp (X : Ω → ℝ) {D A B t : ℝ} (hp : 0 ≤ t)
    (hb : 0 ≤ B) (small : t*B ≤ 1) (jump : ∀ i, |X i| ≤ B)
    (drift : mean P X ≤ D) (size : mean P (fun i => |X i|) ≤ A) :
    mean P (fun i => Real.exp (t * X i)) ≤ Real.exp (t*D+t^2*B*A) := by
  have each (i : Ω) :
      Real.exp (t * X i) ≤ 1 + t * X i + (t^2*B) * |X i| := by
    have sh : |t*X i| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg hp]
      exact (mul_le_mul_of_nonneg_left (jump i) hp).trans small
    have a := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le sh)).2
    have b := mul_le_mul_of_nonneg_right (jump i) (abs_nonneg (X i))
    rw [←sq, sq_abs] at b
    linarith only [a,mul_le_mul_of_nonneg_left b (sq_nonneg t)]
  apply (mean_mono P each).trans
  rw [mean_add,mean_add,mean_const,mean_mul,mean_mul]
  have u := mul_le_mul_of_nonneg_left drift hp
  have v := mul_le_mul_of_nonneg_left size (mul_nonneg (sq_nonneg t) hb)
  linarith only [Real.add_one_le_exp (t*D+t^2*B*A),u,v]

variable (K : List Ω → Law Ω)

/-- Adaptive trials. The most recent outcome is stored first. -/
def run : ℕ → List Ω → (List Ω → ℝ) → ℝ
  | 0,h,F => F h
  | n+1,h,F => mean (K h) (fun i => run n (i::h) F)

lemma run_mono {F G : List Ω → ℝ} (n : ℕ) (h : List Ω)
    (bound : ∀ v, v.length = h.length+n → F v ≤ G v) : run K n h F ≤ run K n h G := by
  induction n generalizing h with
  | zero => exact bound h rfl
  | succ n ih =>
    rw [run,run]
    apply mean_mono
    intro i
    exact ih _ (fun v e => bound v (by simp only [List.length_cons] at e;omega))

lemma run_mul (F : List Ω → ℝ) (a : ℝ) (n : ℕ) (h : List Ω) :
    run K n h (fun v => a * F v) = a * run K n h F := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [run,run]
    simp_rw [ih,mean_mul]

theorem process_bound {V : List Ω → ℝ} (n : ℕ) (h : List Ω)
    (step : ∀ v, mean (K v) (fun i => V (i::v)) ≤ V v) :
    run K n h V ≤ V h := by
  induction n generalizing h with
  | zero => exact le_rfl
  | succ n ih =>
    rw [run]
    exact (mean_mono _ fun i => ih (i::h)).trans (step h)

theorem process_markov {V : List Ω → ℝ} (n : ℕ) {a : ℝ} (E : List Ω → Prop)
    [DecidablePred E] (non : ∀ v, 0 ≤ V v)
    (step : ∀ v, mean (K v) (fun i => V (i::v)) ≤ V v)
    (ev : ∀ v, v.length = n → E v → a ≤ V v) :
    a * run K n [] (fun v => if E v then 1 else 0) ≤ V [] := by
  rw [←run_mul]
  apply le_trans _ (process_bound K n [] step)
  apply run_mono
  intro v hv
  rw [List.length_nil,zero_add] at hv
  by_cases h : E v
  · simpa only [h,if_true,mul_one] using ev v hv h
  · simpa only [h,if_false,mul_zero] using non v

end
end ArcColour
