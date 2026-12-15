import OddFrame

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

variable {F : Type*} [Field F]

def coefficients : AffLine F → Vec F
  | (none,b) => (1,0,-b)
  | (some m,b) => (-m,1,-b)

def affine (l : AffLine F) : PG F := normalize (coefficients l)

theorem coef_ne (l : AffLine F) : coefficients l ≠ 0 := by
  rcases l with ⟨_|m,b⟩ <;> simp [coefficients,Prod.ext_iff]

@[simp] theorem affine_inc (l : AffLine F) (v : F × F) :
    Inc (affine l) (.inl v) ↔ intercept l.1 v = l.2 := by
  rw [affine,inc_normalize (coef_ne l)]
  rcases l with ⟨_|m,b⟩ <;> simp [pairing,coefficients,rep,intercept]
  all_goals constructor <;> intro h <;> linear_combination h

@[simp] theorem affine_inf (l : AffLine F) (d : Option F) :
    Inc (affine l) (.inr d) ↔ l.1 = d := by
  rw [affine,inc_normalize (coef_ne l)]
  rcases l with ⟨_|m,b⟩ <;> cases d <;> simp [pairing,coefficients,rep]
  constructor <;> intro h <;> linear_combination -h

@[simp] theorem infinity_inl (v : F × F) : ¬ Inc (infinity F) (.inl v) := by
  simp [Inc,infinity,rep,pairing]

@[simp] theorem infinity_inr (d : Option F) : Inc (infinity F) (.inr d) := by
  cases d <;> simp [Inc,infinity,rep,pairing]

theorem aff_point (l : AffLine F) : ∃ v, Inc (affine l) (.inl v) := by
  rcases l with ⟨_|m,b⟩
  · exact ⟨(b,0),by simp [intercept]⟩
  exact ⟨(0,b),by simp [intercept]⟩

theorem affine_inj : Function.Injective (affine (F := F)) := by
  intro l r he
  have h : l.1 = r.1 := (affine_inf l r.1).mp (by rw [he]; simp)
  obtain ⟨v,hv⟩ := aff_point l
  have hr : Inc (affine r) (.inl v) := he ▸ hv
  rw [affine_inc,h] at hv
  exact Prod.ext h (hv.symm.trans ((affine_inc r _).mp hr))

variable [Fintype F]

theorem pg_card (F : Type*) [Fintype F] :
    Fintype.card (PG F) = Fintype.card F * Fintype.card F + (Fintype.card F+1) := by
  rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_option]

theorem all_lines : insert (infinity F) (univ.image (affine (F := F))) = (univ : Finset (PG F)) := by
  apply eq_univ_of_card
  have n : infinity F ∉ univ.image (affine (F := F)) := by
    intro h
    obtain ⟨l,_,e⟩ := mem_image.mp h
    obtain ⟨v,hv⟩ := aff_point l
    rw [e] at hv
    exact infinity_inl v hv
  rw [card_insert_of_not_mem n,card_image_of_injective _ affine_inj,card_univ,
    Fintype.card_prod,Fintype.card_option,pg_card]
  ring

theorem through_count (p : PG F) :
    (univ.filter (fun l => Inc l p)).card ≤ Fintype.card F + 1 := by
  let s : Finset (PG F) := univ.image (Sum.inr : Option F → PG F)
  have e : s.card = Fintype.card F + 1 := by
    unfold s
    rw [card_image_of_injective _ Sum.inr_injective,card_univ,
      Fintype.card_option]
  rw [← e]
  refine card_le_card_of_injOn (forward p).act ?_ (forward p).act_inj.injOn
  intro l hl
  have h := (at_infinity p l).mp (inc_swap.mp (mem_filter.mp hl).2)
  cases eq : (forward p).act l with
  | inl v => rw [eq] at h; exact False.elim (infinity_inl v h)
  | inr d => exact mem_image_of_mem _ (mem_univ d)

end OddSecants
