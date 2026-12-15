import LargeSpacing

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R : Finset (PG F)}

theorem upper_set {a : ℕ} (ht : (2:F) ≠ 0) (ha : 3*a ≤ Fintype.card F+2) :
    ∃ S : Finset (PG F), S.card = Fintype.card F + 1 + a ∧
      (oddSecants S).card = target a (Fintype.card F) := by
  obtain ⟨T,hT,h⟩ := spacing a ha
  let D := T.image offset
  have hD : D.card = a := (card_image_of_injective _ offset_inj).trans hT
  have dis : conic F ∩ D = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hp,hm⟩ := mem_inter.mp hp
    obtain ⟨t,_,rfl⟩ := mem_image.mp hm
    exact offset_off t hp
  refine ⟨conic F ∆ D,?_,?_⟩
  · have c := delta_size (conic F) D
    rw [dis,card_empty,conic_size,hD] at c
    omega
  have e : Tight (conic F) D := (spaced_ext ht h).tight
  rw [Tight,hD,odd_conic_card ht] at e
  rw [target,show (a+1)*(Fintype.card F+1) =
    Fintype.card F+1 + a * (Fintype.card F+1) by ring,e,Nat.add_sub_cancel]

theorem finish_near {a : ℕ} (ht : (2:F) ≠ 0) (hq : RangeQ a (Fintype.card F))
    (sz : R.card = Fintype.card F + 1 + a)
    (ho : (oddSecants R).card ≤ target a (Fintype.card F))
    (hc : R.card ≤ (conic F ∩ R).card + (18*a+3)) :
    conic F ⊆ R ∧ Eligible (conic F) (conic F ∆ R) ∧
      (oddSecants R).card = target a (Fintype.card F) := by
  let m := (conic F).card - (conic F ∩ R).card
  have le : (conic F ∩ R).card ≤ (conic F).card := card_le_card (inter_subset_left ..)
  have v := delta_size (conic F) R
  have e : (conic F ∆ R).card = a+2*m := by
    unfold m
    rw [conic_size] at v le ⊢
    omega
  have hm : m ≤ 17*a+3 := by unfold m;rw [conic_size];omega
  have t : 2*a+2*m+3 ≤ Fintype.card F := by unfold RangeQ at hq;omega
  have b := toggle_bound (conic_sparse ht) (conic F ∆ R)
  rw [symmDiff_symmDiff_cancel_left,odd_conic_card ht,e] at b
  have he := target_eq hq
  have zero : m = 0 := by
    have := Nat.mul_le_mul_left (2*m) t
    nlinarith
  have eq : (oddSecants R).card = target a (Fintype.card F) := by
    rw [zero] at b
    nlinarith
  have sub : conic F ⊆ R := by
    have h : conic F ∩ R = conic F :=
      eq_of_subset_of_card_le (inter_subset_left ..) (Nat.sub_eq_zero_iff_le.mp zero)
    exact fun x hx => (mem_inter.mp (h.symm ▸ hx : x ∈ conic F ∩ R)).2
  refine ⟨sub,Tight.eligible ?_ (conic_sparse ht),eq⟩
  rw [Tight,odd_conic_card ht,e,symmDiff_symmDiff_cancel_left,zero,eq]
  nlinarith

end Larger

end OddSecants
