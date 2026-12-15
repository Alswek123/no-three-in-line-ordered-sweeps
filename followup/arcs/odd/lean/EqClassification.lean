import EqExternal
noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

variable {F : Type*} [Field F] [Fintype F]

/-- Every minimizer in odd order at least eleven consists of the whole
nonsingular conic and a point lying on exactly two of its tangents.
Both the conic and tangency are expressed in the original plane. -/
theorem equality_large (h : Odd (Fintype.card F)) (hq : 11 ≤ Fintype.card F)
    (S : Finset (PG F)) (size : S.card = Fintype.card F + 2)
    (eq : (oddSecants S).card = 2*Fintype.card F-2) :
    ∃ C : Finset (PG F), ∃ p : PG F, S = insert p C ∧ p ∉ C ∧
      IsConic C ∧ (tangents C p).card = 2 := by
  obtain ⟨n,hn⟩ := empty_line (by omega) size eq
  choose v hv using fun i : S => finite_chart (hn i.val i.property)
  have inj : Function.Injective v := by
    intro i j e
    apply Subtype.ext
    apply (forward n).act_inj
    rw [hv,hv,e]
  have hm : Fintype.card S = Fintype.card F + 2 := by rw [Fintype.card_coe,size]
  let s := genericShift F
  let P := s.pencil v inj hm
  have ht : (2:RatFunc F) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using s.f.injective.ne (odd_char h)
  have exactP : P.odds.card = 2*Fintype.card F-2 := by
    refine le_antisymm ?_ (P.lower_bound ht (odd_order h) h hm)
    rw [← eq]
    refine (s.lift_le v inj hm).trans (card_le_card_of_injOn ((pull n).act ∘ affine) ?_
      ((pull n).act_inj.comp affine_inj).injOn)
    intro l hl
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Function.comp_apply,in_chart S n v hv]
    exact (mem_filter.mp hl).2
  obtain ⟨tr,i,hub⟩ := P.large_hub ht hq hm exactP
  have two : (tangents (S.erase i.val) i.val).card = 2 := by
    rw [tangent_chart S n v hv inj hm i s]
    exact P.ordinary_count (odd_order h) hm exactP tr i hub
  refine ⟨S.erase i.val,i.val,(insert_erase i.property).symm,by simp,?_,two⟩
  apply chart_conic h _ (by rw [card_erase_of_mem i.property,size];omega) _ n
    (fun x hx => hn x (mem_erase.mp hx).2)
  intro l
  by_cases hl : 3 ≤ multiplicity S l
  · obtain ⟨r,rfl⟩ := chart_rich n v hv hl
    have e : multiplicity S ((pull n).act (affine r)) = P.wt (s.code r) := by
      rw [in_chart S n v hv,← s.through_code v inj hm]
      rfl
    rw [e] at hl
    have rich : s.code r ∈ P.rich := P.mem_rich.mpr ⟨mem_image_of_mem _ (mem_univ r.1),hl⟩
    have inc : Inc ((pull n).act (affine r)) i.val := by
      have hi := hub _ rich
      change i ∈ (s.pencil v inj hm).through (s.code r) at hi
      rw [s.through_code] at hi
      rw [inc_change,hv,affine_inc]
      exact (mem_filter.mp hi).2
    rw [multiplicity,filter_erase,card_erase_of_mem (mem_filter.mpr ⟨i.property,inc⟩)]
    change multiplicity S ((pull n).act (affine r)) - 1 ≤ 2
    rw [e,tr _ rich]
  exact (card_le_card (filter_subset_filter (Inc l) (erase_subset i.val S))).trans
    (show multiplicity S l ≤ 2 by omega)
end OddSecants
