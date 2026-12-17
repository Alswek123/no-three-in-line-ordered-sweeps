import FareyCost
import FareyFour

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! A single finite statement for the separation of every two genuine
collinear triples. Positive weights on the support, arbitrary dependence. -/

theorem price_log {n L : ℕ} (hn : 0 < n) (hL : 0 < L)
    {C : ℝ} (hC : 0 ≤ C) :
    fee n L (n/L^6) (n^2/L^6) C ≤ 512000*C*n/L := by
  have s : (↑(n/L^6):ℝ) * L^6 ≤ n := by
    exact_mod_cast Nat.div_mul_le_self n (L^6)
  have t : (↑(n^2/L^6):ℝ) * L^6 ≤ (n:ℝ)^2 := by
    exact_mod_cast Nat.div_mul_le_self (n^2) (L^6)
  have hp : (n:ℝ) > 0 := by positivity
  have hq : (L:ℝ) > 0 := by positivity
  have e : ((n:ℝ) * ↑(n/L^6) + 9 * ↑(n^2/L^6)) * L^6 ≤ 10*(n:ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left s hp.le]
  unfold fee
  rw [div_le_div_iff₀ hp hq]
  exact le_trans (le_of_eq (by ring))
    (le_trans (mul_le_mul_of_nonneg_left e (show 0 ≤ 51200*C by positivity))
      (le_of_eq (by ring)))

def levels (n : ℕ) := Nat.log 2 (n^2) + 1

theorem logarithmic_extraction {n : ℕ} (hn : 0 < n)
    {W : Finset Board} {μ : Board → ℝ}
    (hg : ∀ S ∈ W, S ⊆ grid n) (hf : ∀ S ∈ W, FourFree S)
    (hp : ∀ S ∈ W, 0 < μ S) (mass : ∑ S ∈ W, μ S = 1)
    {C : ℝ} (hC : 0 ≤ C)
    (h6 : Budget W μ 6 (C/(n:ℝ)^6)) (h5 : Budget W μ 5 (C/(n:ℝ)^5)) :
    ∃ S ∈ W, ∃ R ⊆ S, FourFree R ∧
      Far n (n/(levels n)^6) (n^2/(levels n)^6) R ∧
      ∑ A ∈ W, μ A * A.card ≤ (R.card : ℝ) + 512000*C*n/(levels n) := by
  let L := levels n
  have k : 0 < L := Nat.succ_pos _
  have e : n^2 < 2^L := Nat.lt_pow_succ_log_self (by decide) (n^2)
  have a : n ≤ n^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hn
  have r : n < 2^L := lt_of_le_of_lt a e
  have s : n/L^6 < 2^L := lt_of_le_of_lt (Nat.div_le_self _ _) r
  have t : n^2/L^6 < 2^L := lt_of_le_of_lt (Nat.div_le_self _ _) e
  obtain ⟨S,hs,R,hr,p,q,h⟩ := extraction hn r s t hg hp mass hC h6 h5
  have fr := (hf S hs).subset hr
  exact ⟨S,hs,R,hr,fr,combined (Nat.div_le_div_right a) fr p q,
    h.trans (add_le_add (le_refl _) (price_log hn k hC))⟩

theorem realize {n : ℕ} {R : Board} {x y z : Vec} (hg : R ⊆ grid n)
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (e : x ≠ y) (f : x ≠ z) (g : y ≠ z) (h : det (y-x) (z-x) = 0) :
    ∃ c, Good n c ∧ y = x + first c ∧ z = x + last c ∧
      sites x c ⊆ R ∧ (sites x c).card = 3 := by
  obtain ⟨c,gc,s,t⟩ := code_of_collinear (hg hx) (hg hy) (hg hz) e h
  refine ⟨c,gc,s,t,?_,?_⟩
  · rw [sites,← s,← t]
    intro p h0
    simp only [mem_insert,mem_singleton] at h0
    rcases h0 with rfl|rfl|rfl <;> assumption
  · rw [sites,← s,← t]
    exact card_eq_three.mpr ⟨x,y,z,e,f,g,rfl⟩

end Separation
