import UniformFamily

open Finset
noncomputable section
namespace Reveal

variable {V : Type} [Fintype V] [DecidableEq V]
namespace Family
variable (F : Family V) {A : Finset V} {j : ℕ} {x y : V}


def nextProb (A : Finset V) (x : V) := F.prob (insert x A)

omit [Fintype V] in
theorem commute (A : Finset V) (x y : V) :
    F.prob A x * F.nextProb A x y = F.prob A y * F.nextProb A y x := by
  unfold nextProb
  by_cases h : x = y
  · rw [h]
  by_cases hx : x ∈ A
  · rw [F.zero hx, F.zero (mem_insert_of_mem hx : x ∈ insert y A), zero_mul,mul_zero]
  by_cases hy : y ∈ A
  · rw [F.zero hy, F.zero (mem_insert_of_mem hy : y ∈ insert x A), zero_mul,mul_zero]
  have hxy : x ∉ insert y A := by simp [hx,h]
  have hyx : y ∉ insert x A := by simp [hy,Ne.symm h]
  simp only [prob,hits, if_neg hx, if_neg hy, if_neg hxy, if_neg hyx,
    card_insert_of_not_mem hx, card_insert_of_not_mem hy]
  rw [insert_comm y x]
  by_cases hz : F.count (insert x (insert y A)) = 0
  · rw [hz, zero_div, zero_div, mul_zero, mul_zero]
  obtain ⟨T,hT,ht⟩ := F.support.mp ((F.nonneg _).lt_of_ne (Ne.symm hz))
  obtain ⟨xt,yt,st⟩ := (show x ∈ T ∧ y ∈ T ∧ A ⊆ T by simpa [insert_subset_iff] using ht)
  have ux := (F.support.mpr ⟨T,hT,insert_subset_iff.mpr ⟨xt,st⟩⟩).ne'
  have uy := (F.support.mpr ⟨T,hT,insert_subset_iff.mpr ⟨yt,st⟩⟩).ne'
  rw [div_mul_div_comm, div_mul_div_comm]
  simp only [div_eq_mul_inv, mul_inv_rev]
  calc
    _ = F.count (insert x (insert y A)) * (F.count A * (↑(F.m-A.card : ℕ)))⁻¹ *
          (↑(F.m - (A.card+1) : ℕ) : ℝ)⁻¹ := by
      rw [← one_mul (F.count (insert x (insert y A)) * _ * _), ← mul_inv_cancel₀ ux]
      ring
    _ = _ := by
      rw [← one_mul (F.count (insert x (insert y A)) * _ * _), ← mul_inv_cancel₀ uy]
      ring

theorem law (a : F.Valid A j) (hj : j+1 < F.m) :
    PairLaw (F.prob A) (F.nextProb A) := by
  exact ⟨F.nn A, F.norm a (by omega), fun x => F.nn (insert x A),
    fun _ hx => F.norm (F.valid_insert a hx) hj, F.commute A⟩

def step (f : Finset V → ℝ) (A : Finset V) : ℝ :=
  ∑ x, F.prob A x * f (insert x A)

def localH (A : Finset V) : ℝ := entropy (F.prob A)
def diff (A : Finset V) : ℝ := F.localH A - F.step F.localH A

theorem diff_eq (a : F.Valid A j) (hj : j+1 < F.m) :
    F.diff A = ∑ x, ∑ y, bill (F.prob A) (F.nextProb A) x y :=
  (F.law a hj).identity

theorem diff_nn (a : F.Valid A j) (hj : j+1 < F.m) : 0 ≤ F.diff A := by
  rw [F.diff_eq a hj]
  exact sum_nonneg fun x _ => sum_nonneg fun y _ => (F.law a hj).cost x y

def logCount (A : Finset V) : ℝ := Real.log (F.count A)

theorem chain (a : F.Valid A j) (hj : j < F.m) :
    F.localH A = F.logCount A + Real.log ((F.m-j : ℕ) : ℝ) - F.step F.logCount A := by
  have hp : 0 < ((F.m - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  have h (x : V) :
      -(F.prob A x * Real.log (F.prob A x)) =
       F.prob A x * (F.logCount A + Real.log ((F.m-j : ℕ) : ℝ))
       - F.prob A x * F.logCount (insert x A) := by
    rcases (F.nn A x).eq_or_lt with hz | hx
    · simp [← hz]
    have hlog : Real.log (F.prob A x) = F.logCount (insert x A) -
        (F.logCount A + Real.log ((F.m-j : ℕ) : ℝ)) := by
      rw [prob,hits,if_neg (F.fresh hx),a.1,
        Real.log_div (F.valid_insert a hx).2.ne' (mul_pos a.2 hp).ne',Real.log_mul a.2.ne' hp.ne']
      rfl
    rw [hlog]
    ring
  simp only [localH,entropy,h,sum_sub_distrib]
  rw [← sum_mul,F.norm a hj,one_mul]
  rfl

end Family
end Reveal
