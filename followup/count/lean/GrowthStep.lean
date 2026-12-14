import Extension
open Finset
noncomputable section
namespace Reveal
namespace Sparse
variable {n m k : ℕ} {U : Finset (Site n)} {C : ℝ}

/-- C pays for the discarded extensions, after division by two site choices. -/
structure Charges {n : ℕ} (U : Finset (Site n)) (C : ℝ) : Prop where
  nn : 0 ≤ C
  enough : 16*((triangles n).card:ℝ) ≤ C*(U.card:ℝ)^2

def a (U : Finset (Site n)) (k : ℕ) := ((inside U k).card:ℝ)
def loss (C : ℝ) (k : ℕ) := C*(k:ℝ)*(k-1)
def growth (U : Finset (Site n)) (k : ℕ) : Prop :=
  (U.card:ℝ)*a U k ≤ 4*((k:ℝ)+1)*a U (k+1)
def step (U : Finset (Site n)) (C : ℝ) (k : ℕ) : Prop :=
  a U k*((U.card:ℝ) - k) ≤ a U (k+1)*((k:ℝ)+1) + loss C k * a U k

theorem an (U : Finset (Site n)) (k : ℕ) : 0 ≤ a U k := by unfold a; positivity

theorem small_loss (hc : Charges U C) (h : 4*C*(m:ℝ)^2 ≤ (U.card:ℝ))
    (hk : k ≤ m) : 4*loss C k ≤ (U.card:ℝ) := by
  have hu : (k:ℝ) ≤ m := by exact_mod_cast hk
  have he : (k:ℝ)*(k-1) ≤ (m:ℝ)^2 := by
    nlinarith only [show 0 ≤ (k:ℝ) by positivity, pow_le_pow_left₀ (by positivity) hu 2]
  unfold loss
  linarith only [h,mul_le_mul_of_nonneg_right he hc.nn]

theorem pay_spoil (hc : Charges U C) (hk : 2 ≤ k) (ha : growth U (k-2)) (hb : growth U (k-1)) :
    ((triangles n).card:ℝ)*a U (k-2) ≤ loss C k * a U k := by
  have ka : k-2+1 = k-1 := by omega
  have kb : k-1+1 = k := by omega
  unfold growth at ha hb
  rw [ka,Nat.cast_sub (by omega : 2 ≤ k)] at ha
  rw [kb,Nat.cast_sub (by omega : 1 ≤ k)] at hb
  norm_num only [Nat.cast_one,Nat.cast_ofNat] at ha hb
  have kg : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have he : (U.card:ℝ)^2*a U (k-2) ≤ 16*(k:ℝ)*(k-1)*a U k := by
    linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg U.card),
      mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr kg)]
  unfold loss
  linarith only [mul_le_mul_of_nonneg_right hc.enough (an U (k-2)),
    mul_le_mul_of_nonneg_right he hc.nn]

theorem use_extension (hc : Charges U C) (hk : k ≤ U.card)
    (ih : ∀ j < k, growth U j) : step U C k := by
  unfold step a
  have e := extension U k
  split at e
  · rename_i h2
    have hx := pay_spoil hc h2 (ih (k-2) (by omega)) (ih (k-1) (by omega))
    unfold a at hx
    refine le_trans ?_ (add_le_add le_rfl hx)
    rw [← Nat.cast_sub hk]
    exact_mod_cast e
  · rename_i h2
    have z : loss C k = 0 := by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> norm_num [loss]
    rw [z,zero_mul,add_zero,← Nat.cast_sub hk]
    rw [add_zero] at e
    exact_mod_cast e

theorem budget (hc : Charges U C) (hm : 2*m ≤ U.card)
    (h : 4*C*(m:ℝ)^2 ≤ (U.card:ℝ)) (hk : k < m) :
    step U C k ∧ growth U k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have s := use_extension hc (by omega : k ≤ U.card) (fun j hj => (ih j hj (by omega)).2)
    have q : 2*(k:ℝ) ≤ (U.card:ℝ) := by exact_mod_cast (show 2*k ≤ U.card by omega)
    refine ⟨s,?_⟩
    unfold step at s
    unfold growth
    linarith only [s,mul_le_mul_of_nonneg_right q (an U k),
      mul_le_mul_of_nonneg_right (small_loss hc h hk.le) (an U k)]

theorem nonempty (hc : Charges U C) (hn : 0 < U.card) (hm : 2*m ≤ U.card)
    (h : 4*C*(m:ℝ)^2 ≤ (U.card:ℝ)) (hk : k ≤ m) :
    0 < a U k := by
  induction k with
  | zero =>
    have h0 : (∅ : Finset (Site n)) ∈ inside U 0 := mem_inside.mpr
      ⟨empty_subset U,card_empty, by simp [legalSet]⟩
    unfold a
    exact_mod_cast card_pos.mpr (show (inside U 0).Nonempty from ⟨_,h0⟩)
  | succ k ih =>
    have b := (budget hc hm h (show k < m by omega)).2
    have e := mul_pos (show 0 < (U.card:ℝ) by positivity) (ih (by omega))
    exact pos_of_mul_pos_right (lt_of_lt_of_le e b) (by positivity)

end Sparse
end Reveal
