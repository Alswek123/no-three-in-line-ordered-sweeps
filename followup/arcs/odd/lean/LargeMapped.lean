import LargeNormalize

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

theorem mapped {a : ℕ} (ha : 1 ≤ a) (hq : RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (sz : S.card = Fintype.card F+1+a)
    (ho : (oddSecants S).card ≤ target a (Fintype.card F)) :
    ∃ T : Projectivity F, (S.image T.act).card ≤
      (conic F ∩ (S.image T.act)).card + (18*a+3) := by
  obtain ⟨n,hn⟩ := has_gap hq S sz ho
  have hf (i : S) : ∃ v : F × F,(forward n).act i.val = .inl v := by
    apply finite_chart
    intro hi
    have pos : 0 < multiplicity S n := card_pos.mpr ⟨i.val,mem_filter.mpr ⟨i.property,hi⟩⟩
    omega
  choose v hv using hf
  have inj : Function.Injective v := by
    intro i j e
    apply Subtype.ext
    apply (forward n).act_inj
    rw [hv,hv,e]
  have hs : (affOdd v).card ≤ (oddSecants S).card := by
    refine card_le_card_of_injOn ((pull n).act ∘ affine) ?_
      ((pull n).act_inj.comp affine_inj).injOn
    intro l hl
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Function.comp_apply,in_chart S n v hv]
    exact (mem_filter.mp hl).2
  obtain ⟨U,C,hC,hi⟩ := to_parabola ha hq h v inj (by rw [Fintype.card_coe,sz]) (hs.trans ho)
  let T := U.after (Projectivity.chartMap n)
  refine ⟨T,?_⟩
  rw [card_image_of_injective _ T.act_inj]
  rw [Fintype.card_coe] at hC
  refine hC.trans (Nat.add_le_add_right ?_ _)
  refine card_le_card_of_injOn (fun i : S => T.act i.val) ?_
    (T.act_inj.comp Subtype.val_injective).injOn
  intro i hI
  refine mem_inter.mpr ⟨?_,mem_image_of_mem _ i.property⟩
  change T.act i.val ∈ _
  rw [show T = U.after (Projectivity.chartMap n) from rfl,U.after_act]
  change U.act ((forward n).act i.val) ∈ _
  rw [hv]
  exact hi i hI

/-- A projective image of the standard conic, augmented by a points off
the conic, each on two tangents, no chord of the added set tangent and
no three of the added points collinear. -/
def Model (a : ℕ) (S : Finset (PG F)) :=
  ∃ (T : Projectivity F) (D : Finset (PG F)), D.card = a ∧
    Disjoint (conic F) D ∧ Eligible (conic F) D ∧ S.image T.act = conic F ∪ D

theorem rigid {a : ℕ} (ha : 1 ≤ a) (hq : RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (sz : S.card = Fintype.card F+1+a)
    (ho : (oddSecants S).card ≤ target a (Fintype.card F)) :
    Model a S ∧ (oddSecants S).card = target a (Fintype.card F) := by
  obtain ⟨T,hc⟩ := mapped ha hq h S sz ho
  let R := S.image T.act
  have s : R.card = Fintype.card F+1+a := (card_image_of_injective _ T.act_inj).trans sz
  have e : (oddSecants R).card = (oddSecants S).card := T.invariant _
  obtain ⟨sub,el,k⟩ := finish_near (odd_char h) hq s (e.le.trans ho) hc
  refine ⟨⟨T,conic F ∆ R,?_,?_,el,?_⟩,e.symm.trans k⟩
  · have c := delta_size (conic F) R
    rw [inter_eq_left.mpr sub,conic_size,s] at c
    omega
  · rw [disjoint_left]
    intro p hp h'
    rw [mem_symmDiff] at h'
    exact h'.elim (fun d => d.2 (sub hp)) (fun d => d.2 hp)
  · change R = _
    ext p
    rw [mem_union,mem_symmDiff]
    have e : p ∈ conic F → p ∈ R := fun h => sub h
    tauto

end Larger

end OddSecants
