import CutSlope
import CutBlocks

namespace CutBoard

set_option maxHeartbeats 2800000
set_option maxRecDepth 6000

open Finset

/-! Bit j in the result records that sites with marker j have weight > r.
The soundness direction alone suffices. -/
def excess (w f : Point → ℕ) : List Point → ℕ → ℕ
  | [], _ => 0
  | a :: l, r =>
    excess w f l r |||
     if decide (r < w a) || (excess w f l (r - w a)).testBit (f a)
     then 2 ^ (f a) else 0

def Flat (T : Finset Point) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, Aligned a b c

def checkMass (w : Point → ℕ) : List Point → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, m :: ms =>
    decide (a.2 ≤ 485) && l.all (fun b => decide (code a < code b)) &&
      decide (w a ≤ 2) && (excess w (key a m) l (4-w a) == 0) && checkMass w l ms

theorem bound_group (w f : Point → ℕ) (l : List Point) (T : Finset Point)
    (z r : ℕ) (sub : T ⊆ l.toFinset) (hs : ∀ b ∈ T, f b = z) (h : r < ∑ b ∈ T, w b) :
    (excess w f l r).testBit z = true := by
  induction l generalizing T r with
  | nil =>
    simp only [List.toFinset_nil, subset_empty] at sub
    simp [sub] at h
  | cons a l ih =>
    rw [excess, Nat.testBit_or, Bool.or_eq_true]
    by_cases ha : a ∈ T
    · have he : T.erase a ⊆ l.toFinset := by
        intro x hx
        obtain ⟨hne,hT⟩ := mem_erase.mp hx
        have hu := sub hT
        rw [List.toFinset_cons, mem_insert] at hu
        exact hu.resolve_left hne
      have hb : (decide (r < w a) || (excess w f l (r-w a)).testBit (f a)) = true := by
        by_cases hlt : r < w a
        · simp [hlt]
        · rw [Bool.or_eq_true,hs _ ha]
          right
          apply ih (T.erase a) (r-w a) he (fun b h => hs b (mem_of_mem_erase h))
          have hi := add_sum_erase T w ha
          omega
      right
      rw [if_pos hb, hs _ ha, Nat.testBit_two_pow_self]
    · left
      apply ih T r _ hs h
      intro x hx
      have hm := sub hx
      rw [List.toFinset_cons, mem_insert] at hm
      exact hm.resolve_left (by rintro rfl; contradiction)

theorem checked_lines (w : Point → ℕ) (l : List Point) (ms : List ℕ)
    (h : checkMass w l ms = true) {T : Finset Point}
    (ht : T ⊆ l.toFinset) (flat : Flat T) : ∑ b ∈ T, w b ≤ 4 := by
  induction l generalizing ms with
  | nil =>
    simp only [List.toFinset_nil, subset_empty] at ht
    simp [ht]
  | cons a l ih =>
    cases ms with
    | nil => simp [checkMass] at h
    | cons m ms =>
      simp only [checkMass,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at h
      by_cases ha : a ∈ T
      · obtain ⟨⟨⟨⟨ha',hle⟩,hc⟩,hex⟩,_⟩ := h
        have he : T.erase a ⊆ l.toFinset := by
          intro x hx
          obtain ⟨hne,hT⟩ := mem_erase.mp hx
          have hu := ht hT
          rw [List.toFinset_cons, mem_insert] at hu
          exact hu.resolve_left hne
        have hsum := add_sum_erase T w ha
        by_cases hnon : (T.erase a).Nonempty
        · obtain ⟨q,hq⟩ := hnon
          have hk : ∀ b ∈ T.erase a, key a m b = key a m q := by
            intro b hb
            exact collide _ _ _ _ (hle _ (List.mem_toFinset.mp (he hb)))
              (hle _ (List.mem_toFinset.mp (he hq))) ha'
              (flat _ ha _ (mem_of_mem_erase hb) _ (mem_of_mem_erase hq))
          by_contra! hn
          have hx := bound_group w (key a m) l _ _ (4-w a) he hk (by omega)
          rw [hex] at hx
          simp at hx
        · rw [not_nonempty_iff_eq_empty.mp hnon, sum_empty] at hsum
          omega
      · apply ih ms h.2
        intro x hx
        have hm := ht hx
        rw [List.toFinset_cons, mem_insert] at hm
        exact hm.resolve_left (by rintro rfl; contradiction)

end CutBoard
