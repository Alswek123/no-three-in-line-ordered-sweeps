import ArcProcess

namespace ArcColour
open Finset
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

noncomputable section
variable {Ω : Type} [Fintype Ω] (K : List Ω → Law Ω)

def difference (X : List Ω → ℝ) (v : List Ω) (i : Ω) := X (i::v) - X v

def budget (D A : ℕ → ℝ) (B t : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, (t * D j + t^2 * B * A j)

def account (X : List Ω → ℝ) (D A : ℕ → ℝ) (B t : ℝ) (v : List Ω) :=
  Real.exp (t * (X v - X []) - budget D A B t v.length)

theorem account_step (X : List Ω → ℝ) (D A : ℕ → ℝ) {B t : ℝ}
    (hp : 0 ≤ t) (hb : 0 ≤ B) (small : t*B ≤ 1) (v : List Ω)
    (jump : ∀ i, |difference X v i| ≤ B)
    (drift : mean (K v) (difference X v) ≤ D v.length)
    (size : mean (K v) (fun i => |difference X v i|) ≤ A v.length) :
    mean (K v) (fun i => account X D A B t (i::v)) ≤ account X D A B t v := by
  let r := t*D v.length + t^2*B*A v.length
  have step (i : Ω) : account X D A B t (i::v) =
      (account X D A B t v / Real.exp r) * Real.exp (t*difference X v i) := by
    unfold account difference budget r
    rw [List.length_cons,sum_range_succ,←Real.exp_sub,←Real.exp_add]
    congr 1
    ring
  simp_rw [step]
  rw [mean_mul]
  have h := one_exp (K v) (difference X v) hp hb small jump drift size
  have b := mul_le_mul_of_nonneg_left h
    (div_nonneg (Real.exp_pos _).le (Real.exp_pos r).le : 0 ≤ account X D A B t v / Real.exp r)
  exact b.trans (le_of_eq (div_mul_cancel₀ _ (Real.exp_pos r).ne'))

theorem tail (X : List Ω → ℝ) (D A : ℕ → ℝ) {B t : ℝ}
    (hp : 0 ≤ t) (hb : 0 ≤ B) (small : t*B ≤ 1)
    (jump : ∀ v i, |difference X v i| ≤ B)
    (drift : ∀ v, mean (K v) (difference X v) ≤ D v.length)
    (size : ∀ v, mean (K v) (fun i => |difference X v i|) ≤ A v.length)
    (n : ℕ) (r : ℝ) :
    run K n [] (fun v => if r ≤ X v - X [] then 1 else 0) ≤
      Real.exp (budget D A B t n - t*r) := by
  have s := fun v => account_step K X D A hp hb small v (jump v) (drift v) (size v)
  have h := process_markov (V:=account X D A B t) (a:=Real.exp (t*r-budget D A B t n))
    K n (fun v => r ≤ X v-X []) (fun v => (Real.exp_pos _).le) s (by
      intro v len hr
      unfold account
      rw [len]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hr hp])
  rw [show account X D A B t [] = 1 by simp [account,budget]] at h
  rw [show Real.exp (budget D A B t n - t*r) =
    1 / Real.exp (t*r-budget D A B t n) by rw [←neg_sub,Real.exp_neg,one_div]]
  exact (le_div_iff₀' (Real.exp_pos _)).mpr h

end
end ArcColour
