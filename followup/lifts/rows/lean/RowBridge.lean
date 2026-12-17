import RowCover

namespace RowPacking

set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
open Finset

def Optima (G : Finset Point) (s : ℕ) (r : ℝ) : Prop :=
  (∃ S ⊆ G, Legal S ∧ S.card = s) ∧
  (∀ S ⊆ G, Legal S → S.card ≤ s) ∧
  (∃ w : Point → ℝ, Feasible G w ∧ (∑ i ∈ G, w i) = r) ∧
  (∀ w : Point → ℝ, Feasible G w → (∑ i ∈ G, w i) ≤ r)

theorem bridge {G A U : Finset Point} {C : Finset ℤ} {s : ℕ} {r : ℝ}
    (hd : Disjoint G A) (h : G ∪ A ⊆ U) (ha : Safe G A)
    (hc : A.card = 2*C.card) (hcover : ∀ i ∈ U \ G, shift i ∈ C)
    (ho : Optima G s r) :
    Optima U (s+2*C.card) (r+2*(C.card : ℝ)) := by
  obtain ⟨⟨S,hS,hlegal,sz⟩,integer,⟨w,hw,sm⟩,fractional⟩ := ho
  obtain ⟨hb,he⟩ := bounded_enlarge ha hS (bound_iff.mpr hlegal) hd
  have hs : S ∪ A ⊆ U := (union_subset_union hS (Subset.refl A)).trans h
  have hg : G ⊆ U := subset_union_left.trans h
  refine ⟨⟨S ∪ A,hs,bound_iff.mp hb,by rw [he,sz,hc]⟩,?_,
       ⟨_, full_lp hw ha,?_⟩,?_⟩
  · intro R hu hl
    have kt : Legal (R ∩ G) :=
      bound_iff.mp (bounded_restrict (bound_iff.mpr hl) inter_subset_left)
    have ku := integer _ inter_subset_right kt
    have h' : ∀ i ∈ R \ G, shift i ∈ C :=
      fun i hi => hcover i (mem_sdiff.mpr ⟨hu (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)
    exact (count_displacements hl h').trans (Nat.add_le_add_right ku _)
  · rw [shifted w h hd,sm,hc]
    norm_num
  · intro a hf
    have kt : Feasible G a :=
      ⟨fun i hi => hf.1 i (hg hi), fun T ht => hf.2 T (ht.trans hg)⟩
    exact (cover_displacements hg hf hcover).trans (add_le_add_right (fractional a kt) _)

end RowPacking
