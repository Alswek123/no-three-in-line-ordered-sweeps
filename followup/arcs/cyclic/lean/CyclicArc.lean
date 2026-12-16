import CyclicBase
-- Affine oval argument adapted from our EqArc module.
noncomputable section
open Polynomial Finset Module
namespace CyclicTriples
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

namespace Oval
variable {F I : Type*} [Field F]
def dir (p q : F × F) : Option F :=
  if q.1=p.1 then none else some ((q.2-p.2)/(q.1-p.1))

def scale (p q : F × F) := if q.1=p.1 then q.2-p.2 else q.1-p.1
def bracket (p q r : F × F) := (q.1-p.1)*(r.2-p.2)-(q.2-p.2)*(r.1-p.1)
def detDir (p q : F × F) (d : Option F) : F :=
  match d with
  | none => q.1-p.1
  | some m => (q.1-p.1)*m-(q.2-p.2)

theorem scale_ne {p q : F × F} (h : p ≠ q) : scale p q ≠ 0 := by
  unfold scale
  split
  · rename_i e
    exact sub_ne_zero.mpr (fun k => h (Prod.ext e k).symm)
  exact sub_ne_zero.mpr (by assumption)

theorem scale_swap (p q : F × F) : scale q p = -scale p q := by
  unfold scale
  rw [eq_comm (a:=p.1) (b:=q.1)]
  split <;> ring

theorem dir_swap (p q : F × F) : dir q p = dir p q := by
  unfold dir
  by_cases h : p.1=q.1
  · simp [h]
  rw [if_neg h,if_neg (Ne.symm h),← neg_sub q.1 p.1,← neg_sub q.2 p.2,neg_div_neg_eq]

theorem factor (p q r : F × F) :
    scale p r * detDir p q (dir p r) = bracket p q r := by
  unfold scale dir bracket
  split_ifs with h
  · simp [detDir,h];ring
  simp only [detDir]
  field_simp [sub_ne_zero.mpr h]
  ring

theorem det_zero (p q : F × F) (d : Option F) :
    detDir p q d = 0 ↔ intercept d p = intercept d q := by
  cases d <;> simp only [detDir,intercept] <;> constructor <;> intro h
  · linear_combination -h
  · linear_combination -h
  · linear_combination h
  · linear_combination h

theorem dir_spec (p q : F × F) : intercept (dir p q) p = intercept (dir p q) q := by
  apply (det_zero p q _).mp
  unfold dir
  split_ifs with h
  · simp [detDir,h]
  simp [detDir,mul_div_cancel₀ _ (sub_ne_zero.mpr h)]

theorem dir_unique {p q : F × F} (ne : p ≠ q) (d : Option F)
    (e : intercept d p = intercept d q) : d = dir p q := by
  rw [← det_zero] at e
  cases d with
  | none => simp only [detDir] at e; simp [dir,sub_eq_zero.mp e]
  | some m =>
    simp only [detDir] at e
    have h : q.1 ≠ p.1 := by
      intro k
      rw [k,sub_self,zero_mul,zero_sub,neg_eq_zero,sub_eq_zero] at e
      exact ne (Prod.ext k e).symm
    simp only [dir,if_neg h,Option.some.injEq,eq_div_iff (sub_ne_zero.mpr h)]
    linear_combination e

variable [Fintype F] [Fintype I]
structure Arc (v : I → F × F) : Prop where
  size : Fintype.card I = Fintype.card F + 1
  inj : Function.Injective v
  few : ∀ l : AffLine F, (affThrough v l).card ≤ 2

namespace Arc
variable {v : I → F × F} (a : Arc v)
include a

theorem distinct (i : I) : Set.InjOn (fun k => dir (v i) (v k)) (↑(univ.erase i) : Set I) := by
  intro j hj k hk he
  have ji := (mem_erase.mp hj).1
  have ki := (mem_erase.mp hk).1
  by_contra jk
  let d := dir (v i) (v j)
  have sub : ({i,j,k} : Finset I) ⊆ affThrough v (d,intercept d (v i)) := by
    intro l hl
    rw [affThrough,mem_filter,and_iff_right (mem_univ _)]
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with h|h|h <;> subst l
    · rfl
    · exact (dir_spec _ _).symm
    change intercept d (v k) = intercept d (v i)
    unfold d
    rw [show dir (v i) (v j) = dir (v i) (v k) from he]
    exact (dir_spec _ _).symm
  have h := (card_le_card sub).trans (a.few _)
  simp [ji.symm,ki.symm,jk] at h

theorem missing (i : I) : ∃ d : Option F, univ.erase d =
    (univ.erase i).image (fun k => dir (v i) (v k)) := by
  let S := (univ.erase i).image (fun k => dir (v i) (v k))
  have size : S.card = Fintype.card F := by
    unfold S
    rw [card_image_of_injOn (a.distinct i),card_erase_of_mem (mem_univ i),card_univ,a.size]
    omega
  have h : (univ \ S).card = 1 := by
    rw [card_sdiff (subset_univ _),card_univ,Fintype.card_option,size]
    omega
  obtain ⟨d,hd⟩ := card_eq_one.mp h
  refine ⟨d,?_⟩
  change univ.erase d = S
  ext k
  have e := Finset.ext_iff.mp hd k
  simp at e ⊢
  rw [e.symm,not_not]

end Arc
end Oval
end CyclicTriples
