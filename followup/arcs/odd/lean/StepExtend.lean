import StepAvoid

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R S : Finset (PG F)}

theorem grow_clean (ht : (2:F) ≠ 0) (hc : Clean R)
    (hb : R.card*(R.card+4) ≤ Fintype.card F) :
    ∃ p ∈ conic F,p ∉ R ∧ Clean (insert p R) := by
  obtain ⟨p,hp,hn,ok⟩ := avoid ht R hb
  refine ⟨p,hp,hn,?_,?_,?_⟩
  · intro l
    unfold multiplicity
    rw [filter_insert]
    split
    · rename_i h
      rw [card_insert_of_not_mem (by exact fun h' => hn (mem_filter.mp h').1)]
      exact Nat.succ_le_succ (ok l h).1
    exact hc.arc l
  · intro y h ne
    rcases mem_insert.mp h with rfl|h
    · contradiction
    exact hc.ext y h ne
  intro l hl
  unfold multiplicity
  rw [filter_insert]
  split
  · rename_i h
    rw [card_insert_of_not_mem (by exact fun h' => hn (mem_filter.mp h').1)]
    exact Nat.succ_le_succ ((ok l h).2 hl).le
  exact hc.tangent l hl

theorem clean_source {b : ℕ} (ht : (2:F) ≠ 0) (hb : 3*b ≤ Fintype.card F+2) :
    ∃ R : Finset (PG F), R.card=b ∧ (conic F ∩ R).card=0 ∧ Clean R := by
  obtain ⟨T,hT,h⟩ := spacing b hb
  let R := T.image offset
  have hR : R.card=b := (card_image_of_injective _ offset_inj).trans hT
  have dis : conic F ∩ R = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hp,hm⟩ := mem_inter.mp hp
    obtain ⟨t,_,rfl⟩ := mem_image.mp hm
    exact offset_off t hp
  refine ⟨R,hR,by rw [dis,card_empty],(exact_delta ht R).2.mp ?_⟩
  have c := delta_size (conic F) R
  rw [dis,card_empty,conic_size] at c
  have e : Tight (conic F) R := (spaced_ext ht h).tight
  rw [Tight,odd_conic_card ht] at e
  nlinarith

theorem changes {b m : ℕ} (ht : (2:F) ≠ 0) (h : (b+m)*(b+m+4) ≤ Fintype.card F) :
    ∃ R : Finset (PG F), R.card=b+m ∧ (conic F ∩ R).card=m ∧ Clean R := by
  induction m with
  | zero => exact clean_source ht (by nlinarith)
  | succ m ih =>
    obtain ⟨R,sz,c,cl⟩ := ih (by nlinarith)
    obtain ⟨p,hp,hn,hp'⟩ := grow_clean ht cl (by rw [sz];nlinarith)
    have e : conic F ∩ insert p R = insert p (conic F ∩ R) := by
      ext y
      simp only [mem_inter,mem_insert]
      by_cases a : y=p
      · simp [a,hp]
      tauto
    refine ⟨insert p R,?_,?_,hp'⟩
    · rw [card_insert_of_not_mem hn,sz];omega
    rw [e,card_insert_of_not_mem (by simp [hn]),c]

end Larger.Inverse

end OddSecants
