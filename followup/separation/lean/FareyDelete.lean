import FareyCover
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! One possible deletion rule and its price for an arbitrary finite law. -/

def witness (B : Board) : Vec := if h : B.Nonempty then h.choose else 0

theorem witness_mem {B : Board} (h : 0 < B.card) : witness B ∈ B := by
  have w := card_pos.mp h
  rw [witness,dif_pos w]
  exact w.choose_spec

def hits (F : Finset Board) (S : Board) := F.filter (fun b => b ⊆ S)

def deletions (F : Finset Board) (S : Board) : Board := (hits F S).image witness

def trim (n L T U : ℕ) (S : Board) : Board :=
  S \ (deletions (six n L T) S ∪ deletions (five n L U) S)

theorem trim_sub (n L T U : ℕ) (S : Board) : trim n L T U S ⊆ S := sdiff_subset

theorem trim_cost (n L T U : ℕ) (S : Board) :
    S.card ≤ (trim n L T U S).card +
      ((hits (six n L T) S).card + (hits (five n L U) S).card) := by
  let D := deletions (six n L T) S ∪ deletions (five n L U) S
  have e : (S ∩ D).card ≤ D.card := card_le_card inter_subset_right
  have h : D.card ≤ (hits (six n L T) S).card + (hits (five n L U) S).card :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
  exact (card_sdiff_add_card_inter S D).symm.le.trans (Nat.add_le_add_left (e.trans h) _)

theorem trim_works {n L T U : ℕ} (hn : n < 2^L) (hT : T < 2^L) (hU : U < 2^L)
    {S : Board} (hg : S ⊆ grid n) :
    Separated n T (trim n L T U S) ∧ Joint n U (trim n L T U S) := by
  apply avoidance hn hT hU ((trim_sub _ _ _ _ _).trans hg)
  · intro b hb h
    have h0 := h.trans (trim_sub _ _ _ _ _)
    have hd : witness b ∈ deletions (six n L T) S :=
      mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,h0⟩,rfl⟩
    have h1 := h (witness_mem (show 0 < b.card by rw [six_size hb]; decide))
    exact (mem_sdiff.mp h1).2 (mem_union_left _ hd)
  · intro b hb h
    have h0 := h.trans (trim_sub _ _ _ _ _)
    have hd : witness b ∈ deletions (five n L U) S :=
      mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,h0⟩,rfl⟩
    have h1 := h (witness_mem (show 0 < b.card by rw [five_size hb]; decide))
    exact (mem_sdiff.mp h1).2 (mem_union_right _ hd)

def Budget (W : Finset Board) (μ : Board → ℝ) (k : ℕ) (z : ℝ) : Prop :=
  ∀ b : Board, b.card = k → ∑ S ∈ W.filter (fun S => b ⊆ S), μ S ≤ z

theorem hit_mean {W F : Finset Board} {μ : Board → ℝ} {k : ℕ} {z : ℝ}
    (h : Budget W μ k z) (hf : ∀ b ∈ F, b.card = k) :
    ∑ S ∈ W, μ S * (hits F S).card ≤ F.card * z := by
  have cmp : (∑ b ∈ F, ∑ S ∈ W.filter (fun S => b ⊆ S), μ S) ≤ F.card * z := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul F
      (fun b => ∑ S ∈ W.filter (fun S => b ⊆ S), μ S) z (fun b hb => h b (hf b hb))
  calc
    _ = ∑ S ∈ W, ∑ b ∈ F, if b ⊆ S then μ S else 0 := by
      apply sum_congr rfl
      intro S _
      unfold hits
      rw [← sum_boole (α := ℝ), mul_sum]
      simp
    _ = ∑ b ∈ F, ∑ S ∈ W.filter (fun S => b ⊆ S), μ S := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ _ := cmp

end Separation
