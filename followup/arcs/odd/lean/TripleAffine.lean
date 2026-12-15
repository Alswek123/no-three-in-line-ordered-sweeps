import TripleMinimum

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

/-- Affine collinear triples counted once per line. The vertical direction
is denoted by none and all other directions by their slope. -/
def affTriples (S : Finset (F × F)) :=
  ∑ l : AffLine F, (S.filter fun v => intercept l.1 v = l.2).card.choose 3

def embedSet (S : Finset (F × F)) : Finset (PG F) :=
  S.image (Sum.inl : F × F → PG F)

omit [Field F] [Fintype F] in
@[simp] theorem embed_size (S : Finset (F × F)) : (embedSet S).card = S.card :=
  card_image_of_injective _ Sum.inl_injective

theorem embed_triples (S : Finset (F × F)) : triples (embedSet S) = affTriples S := by
  have n : infinity F ∉ univ.image (affine (F := F)) := by
    intro h
    obtain ⟨l,_,e⟩ := mem_image.mp h
    obtain ⟨v,hv⟩ := aff_point l
    rw [e] at hv
    exact infinity_inl v hv
  have z : multiplicity (embedSet S) (infinity F) = 0 := by
    rw [multiplicity,embedSet,card_filter,sum_image Sum.inl_injective.injOn]
    simp
  rw [triples,← all_lines,sum_insert n,z,Nat.choose_eq_zero_of_lt (by decide : 0 < 3),
    zero_add,sum_image affine_inj.injOn]
  apply sum_congr rfl
  intro l _
  rw [multiplicity,embedSet,card_filter,card_filter,sum_image Sum.inl_injective.injOn]
  simp only [affine_inc]

theorem Projectivity.triple_invariant (T : Projectivity F) (S : Finset (PG F)) :
    triples (S.image T.act) = triples S := by
  have e : univ.image T.pullback.act = (univ : Finset (PG F)) := by
    apply eq_univ_of_card
    rw [card_image_of_injective _ T.pullback.act_inj,card_univ]
  unfold triples
  conv_rhs => rw [← e,sum_image T.pullback.act_inj.injOn]
  simp only [T.multi]

theorem triple_transfer (S : Finset (PG F)) {n : PG F} (hn : multiplicity S n = 0) :
    ∃ A : Finset (F × F), A.card = S.card ∧ affTriples A = triples S := by
  have hf (i : S) : ∃ v : F × F,(forward n).act i.val = .inl v := by
    apply finite_chart
    intro hi
    have pos : 0 < multiplicity S n := card_pos.mpr ⟨i.val,mem_filter.mpr ⟨i.property,hi⟩⟩
    omega
  choose v hv using hf
  let T := Projectivity.chartMap n
  let A := univ.image v
  have e : embedSet A = S.image T.act := by
    rw [embedSet,show A = univ.image v from rfl,image_image]
    ext p
    simp only [mem_image,mem_univ,true_and,Function.comp_apply,← hv,Subtype.exists]
    constructor <;> rintro ⟨a,ha,h⟩ <;> exact ⟨a,ha,h⟩
  refine ⟨A,?_,?_⟩
  · rw [← embed_size,e,card_image_of_injective _ T.act_inj]
  rw [← embed_triples,e,T.triple_invariant]

end Larger

end OddSecants
