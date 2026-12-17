import SplitFarey

open Finset
open scoped Classical
noncomputable section
namespace Reveal
namespace Layers
set_option maxHeartbeats 1900000

/-! Finite union estimates with real right-hand sides. -/

variable {ι κ : Type}

theorem sum_cover {s : Finset ι} {a : Finset κ} (f : κ → Finset ι)
    (sub : ∀ i ∈ s, ∃ j ∈ a, i ∈ f j) {w : κ → ℝ}
    (cost : ∀ j ∈ a, ((f j).card:ℝ) ≤ w j) :
    (s.card:ℝ) ≤ ∑ j ∈ a, w j := by
  have v : s ⊆ a.biUnion f := fun i hi => mem_biUnion.mpr (sub i hi)
  have h := (card_le_card v).trans card_biUnion_le
  exact le_trans (by exact_mod_cast h : (s.card:ℝ) ≤ ∑ j ∈ a, ((f j).card:ℝ))
    (sum_le_sum cost)

theorem mul_cover {s : Finset ι} {a : Finset κ} (f : κ → Finset ι)
    (sub : ∀ i ∈ s, ∃ j ∈ a, i ∈ f j) {C : ℝ}
    (cost : ∀ j ∈ a, ((f j).card:ℝ) ≤ C) :
    (s.card:ℝ) ≤ a.card*C := by
  simpa only [sum_const, nsmul_eq_mul] using
    sum_cover (w := fun _ => C) f sub cost

abbrev ListOfStrips := Finset Strip

def Small (K W : ℝ) (L : ListOfStrips) :=
  (∀ B ∈ L, 0 ≤ B.2) ∧ (L.card:ℝ) ≤ K ∧ (∑ B ∈ L, B.2) ≤ W

def hit (L : ListOfStrips) (u : ℝ) := ∃ B ∈ L, inside B u

theorem list_card {G : Finset ι} {L : ListOfStrips} {H : ℕ} {K W : ℝ}
    (fr : ι → Fr) (red : ∀ i ∈ G, Reduced H (fr i)) (inj : Set.InjOn fr (↑G))
    (size : Small K W L) (all : ∀ i ∈ G, hit L (value (fr i))) :
    (G.card:ℝ) ≤ K+4*(H:ℝ)^2*W := by
  let f := fun B => G.filter (fun i => inside B (value (fr i)))
  have a : ∀ i ∈ G, ∃ B ∈ L, i ∈ f B := by
    intro i hi
    obtain ⟨B,hB,hv⟩ := all i hi
    exact ⟨B,hB,mem_filter.mpr ⟨hi,hv⟩⟩
  have b : ∀ B ∈ L, ((f B).card:ℝ) ≤ 1+4*(H:ℝ)^2*B.2 := by
    intro B hb
    apply strip_card (B := B) fr _ _ (size.1 B hb)
    · exact fun i hi => (mem_filter.mp hi).2
    · exact fun i hi => red i (mem_filter.mp hi).1
    · exact fun i hi j hj h => inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 h
  have m := sum_cover (w := fun B => 1+4*(H:ℝ)^2*B.2) f a b
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum] at m
  exact m.trans (add_le_add size.2.1 (mul_le_mul_of_nonneg_left size.2.2 (by positivity)))

abbrev Tail := ℕ × ℕ × ℕ

def words (n H : ℕ) := range 48 ×ˢ range (n / H) ×ˢ range (n / H)

theorem words_count {n H : ℕ} :
    ((words n H).card:ℝ)*H^2 ≤ 48*(n:ℝ)^2 := by
  simp only [words, card_product, card_range]
  have m := Nat.div_mul_le_self n H
  have a : (n/H)*(n/H)*H^2 ≤ n^2 := by
    rw [← sq, ← mul_pow]
    exact Nat.pow_le_pow_left m 2
  exact_mod_cast (show 48*(n/H*(n/H))*H^2 ≤ 48*n^2 by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ a)

theorem lift_cost {n H B : ℕ} {K W : ℝ} (bh : B ≤ 2*H) (bp : 0 < B)
    (hk : 0 ≤ K) (hw : 0 ≤ W) :
    ((words n H).card:ℝ)*(K+4*(H:ℝ)^2*W) ≤ 192*(n:ℝ)^2*(K/B^2+W) := by
  have e := words_count (n:=n) (H:=H)
  have y : (B:ℝ) ≤ 2*H := by exact_mod_cast bh
  have t : (B:ℝ)^2 ≤ 4*(H:ℝ)^2 := by nlinarith
  have v : ((words n H).card:ℝ) * (B:ℝ)^2 ≤ 192*(n:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_left t
      (by positivity : (0:ℝ) ≤ (words n H).card),e]
  have u : ((words n H).card:ℝ)*K ≤ 192*(n:ℝ)^2*(K/B^2) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < (B:ℝ)^2)]
    linarith only [mul_le_mul_of_nonneg_right v hk]
  linarith only [u,mul_le_mul_of_nonneg_right e hw]

end Layers
end Reveal
