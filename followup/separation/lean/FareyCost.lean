import FareyDelete
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! Explicit finite loss. No independence assumptions on the underlying
distribution are used. -/

def fee (n L T U : ℕ) (C : ℝ) : ℝ :=
  51200 * C * (L:ℝ)^5 * (n*T+9*(U:ℝ)) / n

theorem price {n L T U : ℕ} (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C) :
    (six n L T).card * (C / (n:ℝ)^6) + (five n L U).card * (C / (n:ℝ)^5)
      ≤ fee n L T U C := by
  have s : ((six n L T).card : ℝ) ≤ 51200*T*(L:ℝ)^5*n^6 := by
    exact_mod_cast six_bound n L T
  have t : ((five n L U).card : ℝ) ≤ 460800*U*(L:ℝ)^5*n^4 := by
    exact_mod_cast five_bound n L U
  refine (add_le_add (mul_le_mul_of_nonneg_right s
    (show 0 ≤ C/(n:ℝ)^6 by positivity)) (mul_le_mul_of_nonneg_right t
    (show 0 ≤ C/(n:ℝ)^5 by positivity))).trans ?_
  have nz : (n:ℝ) ≠ 0 := by positivity
  unfold fee
  apply le_of_eq
  field_simp
  ring

theorem expected_cost {n L T U : ℕ} (hn : 0 < n)
    {W : Finset Board} {μ : Board → ℝ} (hp : ∀ S ∈ W, 0 ≤ μ S)
    {C : ℝ} (hC : 0 ≤ C)
    (h6 : Budget W μ 6 (C/(n:ℝ)^6)) (h5 : Budget W μ 5 (C/(n:ℝ)^5)) :
    ∑ S ∈ W, μ S * S.card ≤
      (∑ S ∈ W, μ S * (trim n L T U S).card) + fee n L T U C := by
  have a := hit_mean (F := six n L T) h6 (fun _ h => six_size h)
  have b := hit_mean (F := five n L U) h5 (fun _ h => five_size h)
  refine le_trans ?_ (add_le_add (le_refl _)
    (le_trans (add_le_add a b) (price hn hC)))
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro S hS
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp S hS)
  exact_mod_cast trim_cost n L T U S

theorem extraction {n L T U : ℕ} (hn : 0 < n) (hL : n < 2^L)
    (hT : T < 2^L) (hU : U < 2^L) {W : Finset Board} {μ : Board → ℝ}
    (hg : ∀ S ∈ W, S ⊆ grid n) (hp : ∀ S ∈ W, 0 < μ S) (mass : ∑ S ∈ W, μ S = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (h6 : Budget W μ 6 (C/(n:ℝ)^6)) (h5 : Budget W μ 5 (C/(n:ℝ)^5)) :
    ∃ S ∈ W, ∃ R ⊆ S, Separated n T R ∧ Joint n U R ∧
      ∑ A ∈ W, μ A * A.card ≤ (R.card : ℝ) + fee n L T U C := by
  let M := ∑ S ∈ W, μ S * S.card
  have h := expected_cost (L := L) (T := T) (U := U) hn (fun S a => (hp S a).le)
             hC h6 h5
  have mean : (∑ S ∈ W, μ S * M) ≤
      ∑ S ∈ W, μ S * ((trim n L T U S).card + fee n L T U C) := by
    simp only [mul_add, sum_add_distrib,← sum_mul, mass,one_mul]
    exact h
  have hw : W.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at mass
    exact zero_ne_one mass
  obtain ⟨S,hS,he⟩ := exists_le_of_sum_le hw mean
  obtain ⟨a,b⟩ := trim_works hL hT hU (hg S hS)
  exact ⟨S,hS,_,trim_sub _ _ _ _ _,a,b,le_of_mul_le_mul_left he (hp _ hS)⟩

end Separation
