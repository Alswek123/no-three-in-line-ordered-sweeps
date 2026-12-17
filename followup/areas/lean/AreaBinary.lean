import AreaBase

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

variable [Fintype I] [Fintype K] [Field F] [Fintype F]

def group (w : I → K) (A B : K) := fiber w A ∪ fiber w B

omit [Fintype K] in
theorem mem_group {w : I → K} {i : I} {A B : K} :
    i ∈ group w A B ↔ w i = A ∨ w i = B := by
  simp only [group,mem_union,mem_fiber]

omit [Fintype K] in
theorem group_card (w : I → K) {A B : K} (ne : A ≠ B) :
    (group w A B).card = (fiber w A).card + (fiber w B).card := by
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun i ha hb => ne ((mem_fiber.mp ha).symm.trans (mem_fiber.mp hb))

structure Binary (w : I → K) (v : I → F × F) : Prop where
  four : Fintype.card K = 4
  odd : Odd (Fintype.card F)
  big : 7 ≤ Fintype.card F
  size : Fintype.card I = 2*Fintype.card F + 1
  avoids : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → w i = w j → det (v i) (v j) (v k) ≠ 0

namespace Binary
variable {w : I → K} {v : I → F × F} (b : Binary w v)
include b

theorem arc_set (A B : K) : Cap (fun i : group w A B => v i.val) := by
  intro i j k ij ik jk hh
  have ht : w i = w j ∨ w i = w k ∨ w j = w k := by
    have hi := mem_group.mp i.property
    have hj := mem_group.mp j.property
    have hk := mem_group.mp k.property
    rcases hi with hi|hi <;> rcases hj with hj|hj <;> rcases hk with hk|hk <;>
      simp [hi,hj,hk]
  rcases ht with h|h|h
  · exact b.avoids _ _ _ (Subtype.val_injective.ne ij) (Subtype.val_injective.ne ik)
      (Subtype.val_injective.ne jk) h hh
  · apply b.avoids _ _ _ (Subtype.val_injective.ne ik) (Subtype.val_injective.ne ij)
      (Subtype.val_injective.ne jk.symm) h
    unfold det at *
    linear_combination -hh
  · apply b.avoids _ _ _ (Subtype.val_injective.ne jk) (Subtype.val_injective.ne ij.symm)
      (Subtype.val_injective.ne ik.symm) h
    unfold det at *
    linear_combination hh

theorem pair_bound {A B : K} (ne : A ≠ B) :
    (fiber w A).card + (fiber w B).card ≤ Fintype.card F + 1 := by
  rw [← group_card w ne]
  simpa only [Fintype.card_coe] using (b.arc_set A B).bound b.odd

theorem max_size (A : K) : (fiber w A).card ≤ (Fintype.card F+1)/2 := by
  let D := (univ : Finset K).erase A
  have hd : D.card = 3 := by
    unfold D
    rw [card_erase_of_mem (mem_univ _),card_univ,b.four]
  have hu := sum_le_sum (s:=D) (fun x hx => b.pair_bound (mem_erase.mp hx).1)
  rw [sum_add_distrib,sum_const,sum_const,hd,smul_eq_mul,smul_eq_mul] at hu
  have he := sum_erase_add (s:=univ) (fun x => (fiber w x).card) (mem_univ A)
  rw [total,b.size] at he
  dsimp only at he
  unfold D at hu
  obtain ⟨m,hm⟩ := b.odd
  omega

theorem sizes :
    ∃ A B C D : K, A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧
    (fiber w A).card = (Fintype.card F+1)/2 ∧
    (fiber w B).card = (Fintype.card F+1)/2 ∧
    (fiber w C).card = (Fintype.card F+1)/2 ∧
    (fiber w D).card + 1 = (Fintype.card F+1)/2 := by
  let r := (Fintype.card F+1)/2
  let miss := fun x => r - (fiber w x).card
  have hu : ∑ x, miss x = 1 := by
    have h : ∑ x, (miss x + (fiber w x).card) = ∑ _ : K, r := by
      exact sum_congr rfl (fun x _ => Nat.sub_add_cancel (b.max_size x))
    rw [sum_add_distrib,total,b.size,sum_const,card_univ,b.four,smul_eq_mul] at h
    obtain ⟨t,ht⟩ := b.odd
    unfold r at h
    omega
  obtain ⟨D,_,hd⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x, miss x ≠ 0 by omega)
  have hm := single_le_sum (s:=univ) (f:=miss) (fun _ _ => Nat.zero_le _) (mem_univ D)
  rw [hu] at hm
  let S := (univ : Finset K).erase D
  have hs : S.card = 3 := by
    unfold S
    rw [card_erase_of_mem (mem_univ _),card_univ,b.four]
  have e := sum_erase_add (s:=univ) miss (mem_univ D)
  rw [hu] at e
  have small (x : K) (hx : x ∈ S) : (fiber w x).card = (Fintype.card F+1)/2 := by
    have v1 := single_le_sum (s:=univ.erase D) (f:=miss) (fun _ _ => Nat.zero_le _) hx
    have v2 := b.max_size x
    unfold miss r at *
    omega
  obtain ⟨a,ha,c,hc,f,hf,ac,af,cf⟩ := two_lt_card.mp (show 2 < S.card by omega)
  refine ⟨a,c,f,D,ac,af,(mem_erase.mp ha).1,cf,(mem_erase.mp hc).1,(mem_erase.mp hf).1,
    small a ha,small c hc,small f hf,?_⟩
  unfold miss r at *
  omega

end Binary

end LatticeAreas
