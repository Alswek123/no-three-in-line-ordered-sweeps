import LargeMapped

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

theorem model_exact {a : ℕ} (h : Odd (Fintype.card F)) {S : Finset (PG F)} (m : Model a S) :
    S.card = Fintype.card F+1+a ∧ (oddSecants S).card = target a (Fintype.card F) := by
  obtain ⟨T,D,hD,dis,ok,e⟩ := m
  have hd : conic F ∆ D = conic F ∪ D := by
    ext p
    have hp : p ∈ conic F → p ∉ D := fun h => disjoint_left.mp dis h
    rw [mem_symmDiff,mem_union]
    tauto
  constructor
  · rw [← card_image_of_injective _ T.act_inj,e,card_union_of_disjoint dis,conic_size,hD]
  have t := ok.tight
  rw [Tight,hd,← e,T.invariant,hD,odd_conic_card (odd_char h)] at t
  rw [target,show (a+1)*(Fintype.card F+1) =
    Fintype.card F+1 + a * (Fintype.card F+1) by ring,t,Nat.add_sub_cancel]

theorem equality {a : ℕ} (ha : 1 ≤ a) (hq : RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) (S : Finset (PG F)) :
    S.card = Fintype.card F+1+a ∧ (oddSecants S).card = target a (Fintype.card F) ↔
      Model a S := by
  exact ⟨fun e => (rigid ha hq h S e.1 e.2.le).1,model_exact h⟩

theorem lower {a : ℕ} (ha : 1 ≤ a) (hq : RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) (S : Finset (PG F))
    (sz : S.card = Fintype.card F+1+a) :
    target a (Fintype.card F) ≤ (oddSecants S).card := by
  by_contra! t
  exact t.ne (rigid ha hq h S sz t.le).2

theorem least_odd {a : ℕ} (ha : 1 ≤ a) (hq : RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) :
    IsLeast {k : ℕ | ∃ S : Finset (PG F), S.card = Fintype.card F+1+a ∧
      (oddSecants S).card = k} (target a (Fintype.card F)) := by
  refine ⟨upper_set (odd_char h) (by unfold RangeQ at hq;omega),?_⟩
  rintro _ ⟨S,sz,rfl⟩
  exact lower ha hq h S sz

theorem least_lines {a : ℕ} (ha : 1 ≤ a) (hq : RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) :
    IsLeast {k : ℕ | ∃ R : Finset (Finset (PG F)),
      (∀ L ∈ R, IsLine L) ∧ R.card = Fintype.card F+1+a ∧ (sumLines R).card = k}
      (target a (Fintype.card F)) := by
  constructor
  · obtain ⟨S,hs,he⟩ := (least_odd ha hq h).1
    refine ⟨S.image linePoints,?_,?_,?_⟩
    · intro L hL
      obtain ⟨l,_,rfl⟩ := mem_image.mp hL
      exact is_line_iff.mpr ⟨l,rfl⟩
    · rw [card_image_of_injective _ equation_unique,hs]
    rw [duality,he]
  rintro k ⟨R,ok,size,rfl⟩
  obtain ⟨S,rfl,e⟩ := coordinates R ok
  rw [duality]
  exact lower ha hq h S (e.trans size)

end Larger

end OddSecants
