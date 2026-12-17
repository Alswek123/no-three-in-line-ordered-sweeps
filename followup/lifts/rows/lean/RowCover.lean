import RowAnchor
import RowGrid

namespace RowPacking

set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
open Finset

theorem bound_iff {U : Finset Point} : Bounded U ↔ Legal U := by
  constructor
  · intro h a ha b hb c hc hab hac hbc hal
    have hs : ({a,b,c} : Finset Point) ⊆ U := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl <;> assumption
    have hf : hit a b c = true := by
      simp only [hit,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
      exact ⟨⟨⟨hab,hac⟩,hbc⟩,hal⟩
    have hh := h _ hs (flat_three hf)
    exact (not_lt_of_ge hh) (two_lt_card_iff.mpr
      ⟨a,b,c,by simp,by simp,by simp,hab,hac,hbc⟩)
  · intro h T ht hf
    by_contra! hbad
    obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hbad
    exact h a (ht ha) b (ht hb) c (ht hc) hab hac hbc (hf _ ha _ hb _ hc)

def shift (p : Point) := (p.2 : ℤ) - p.1

theorem shifted_line {a b c : Point}
    (h : shift a = shift b) (k : shift a = shift c) : Aligned a b c := by
  unfold shift at h k
  unfold Aligned det
  apply Int.ofNat_inj.mp
  push_cast
  linear_combination ((c.1 : ℤ)-a.1)*h + ((a.1 : ℤ)-b.1)*k

theorem fibre (U : Finset Point) (j : ℤ) :
    Flat (U.filter (fun i => shift i = j)) := by
  intro a ha b hb c hc
  exact shifted_line ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    ((mem_filter.mp ha).2.trans (mem_filter.mp hc).2.symm)

theorem cover_displacements {U G : Finset Point} {w : Point → ℝ} {C : Finset ℤ}
    (h : G ⊆ U) (hw : Feasible U w) (hc : ∀ i ∈ U \ G, shift i ∈ C) :
    ∑ i ∈ U, w i ≤ (∑ i ∈ G, w i) + 2*(C.card : ℝ) := by
  have hu : (∑ i ∈ U \ G, w i) ≤ ∑ _j ∈ C, (2:ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hc w]
    apply Finset.sum_le_sum
    intro j _
    exact hw.2 _ (fun i hi => (mem_sdiff.mp (mem_filter.mp hi).1).1) (fibre (U \ G) j)
  rw [← sum_sdiff (f := w) h]
  simp only [sum_const,nsmul_eq_mul] at hu
  linarith

theorem count_displacements {S G : Finset Point} {C : Finset ℤ}
    (h : Legal S) (hc : ∀ i ∈ S \ G, shift i ∈ C) :
    S.card ≤ (S ∩ G).card + 2*C.card := by
  have hu : (∑ _i ∈ S \ G, (1:ℕ)) ≤ ∑ _j ∈ C, (2:ℕ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hc (fun _ => (1:ℕ))]
    apply Finset.sum_le_sum
    intro j _
    simpa using bound_iff.mpr h _ (fun _ hi => (mem_sdiff.mp (mem_filter.mp hi).1).1)
       (fibre (S \ G) j)
  have hi : (S \ G).card ≤ C.card * 2 := by simpa using hu
  have ha := card_sdiff_add_card_inter S G
  omega

end RowPacking
