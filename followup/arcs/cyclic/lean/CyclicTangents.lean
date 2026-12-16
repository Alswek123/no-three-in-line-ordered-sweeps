import CyclicArc
-- Affine oval argument adapted from our EqTangent module.
noncomputable section
open Polynomial Finset Module
namespace CyclicTriples
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

namespace Oval
variable {F I : Type*} [Field F] [Fintype F] [Fintype I]
def allDir (p q : F × F) :=
  ∏ d ∈ univ.erase (dir p q), detDir p q d
def other (v : I → F × F) (i j : I) :=
  ∏ k ∈ (univ.erase i).erase j, bracket (v i) (v j) (v k)
def normProd (v : I → F × F) (i : I) :=
  ∏ k ∈ univ.erase i, scale (v i) (v k)
omit [Fintype I] in
theorem allDir_ne {p q : F × F} (ne : p ≠ q) : allDir p q ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro d hd e
  exact (mem_erase.mp hd).1 (dir_unique ne d ((det_zero _ _ _).mp e))

omit [Fintype F] in
theorem norm_ne {v : I → F × F} (inj : Function.Injective v) (i : I) : normProd v i ≠ 0 :=
  prod_ne_zero_iff.mpr (fun _ hk => scale_ne (inj.ne (mem_erase.mp hk).1.symm))

omit [Fintype I] in
theorem all_swap (odd : Odd (Fintype.card F)) (p q : F × F) : allDir q p = -allDir p q := by
  have aux (d : Option F) : detDir q p d = -detDir p q d := by
    cases d <;> simp only [detDir] <;> ring
  unfold allDir
  rw [dir_swap p q,prod_congr rfl (g:=fun d => (-1:F)*detDir p q d)
    (fun d _ => by simp [aux]),prod_mul_distrib,prod_const,card_erase_of_mem
      (mem_univ _),card_univ,Fintype.card_option,Nat.add_sub_cancel,odd.neg_one_pow,neg_one_mul]

omit [Fintype F] in
theorem other_swap {v : I → F × F} (even : Even (Fintype.card I-2))
    {i j : I} (ij : i ≠ j) : other v j i = other v i j := by
  have e : (univ.erase j).erase i = (univ.erase i).erase j := by ext; simp [and_comm]
  have card : ((univ.erase i).erase j).card = Fintype.card I-2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ij.symm,mem_univ _⟩),card_erase_of_mem
      (mem_univ _),card_univ]
    omega
  unfold other
  rw [e,prod_congr rfl (g:=fun k => (-1:F)*bracket (v i) (v j) (v k))
    (fun k _ => by unfold bracket;ring),prod_mul_distrib,prod_const,card,even.neg_one_pow,one_mul]

namespace Arc
variable {v : I → F × F} (a : Arc v)
def tangent (i : I) := (a.missing i).choose
def val (i j : I) := detDir (v i) (v j) (a.tangent i) / normProd v i

theorem product_rule {i j : I} (ij : i ≠ j) :
    a.val i j * other v i j = allDir (v i) (v j) / scale (v i) (v j) := by
  let s := (univ.erase i).erase j
  let d := fun k => dir (v i) (v k)
  let f := detDir (v i) (v j)
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨ij.symm,mem_univ _⟩
  have t : univ.erase (a.tangent i) = (univ.erase i).image d := (a.missing i).choose_spec
  have tn : a.tangent i ∉ (univ.erase i).image d := by rw [← t];simp
  have seteq : univ.erase (d j) = insert (a.tangent i) (s.image d) := by
    ext r
    have h : r ≠ a.tangent i ↔ r ∈ (univ.erase i).image d := by rw [← t];simp
    by_cases e : r = a.tangent i
    · subst r
      have ne : a.tangent i ≠ d j := fun g => tn (g.symm ▸ mem_image_of_mem d hj)
      simp [ne]
    rw [mem_erase,mem_insert,or_iff_right e,and_iff_left (mem_univ r)]
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (h.mp e)
    constructor
    · intro n
      exact mem_image_of_mem d (mem_erase.mpr ⟨fun g => n (congrArg d g),hk⟩)
    intro y g
    obtain ⟨l,hl,el⟩ := mem_image.mp y
    exact (mem_erase.mp hl).1 (a.distinct i (mem_erase.mp hl).2 hj (el.trans g))
  have ss : s ⊆ univ.erase i := erase_subset _ _
  have tot : allDir (v i) (v j) = f (a.tangent i) * ∏ k ∈ s, f (d k) := by
    change (∏ b ∈ univ.erase (d j),f b) = _
    rw [seteq,prod_insert (fun h => tn (image_subset_image ss h)),prod_image ((a.distinct i).mono ss)]
  have e : other v i j = (∏ k ∈ s, scale (v i) (v k)) * ∏ k ∈ s,f (d k) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl (fun k _ => (factor _ _ _).symm)
  have ns := norm_ne a.inj i
  have sc := scale_ne (a.inj.ne ij)
  rw [val,div_mul_eq_mul_div,div_eq_div_iff ns sc,e,tot,normProd,← mul_prod_erase _ _ hj]
  change f (a.tangent i) * _ * _ = _ * (_ * ∏ k ∈ s,scale (v i) (v k))
  ring

theorem symmetric (odd : Odd (Fintype.card F)) {i j : I} (ij : i ≠ j) :
    a.val i j = a.val j i ∧ a.val i j ≠ 0 := by
  have h := a.product_rule ij
  have e := a.product_rule ij.symm
  have ev : Even (Fintype.card I-2) := by
    obtain ⟨k,hk⟩ := odd
    exact ⟨k,by rw [a.size,hk];omega⟩
  rw [other_swap ev ij,all_swap odd,scale_swap,neg_div_neg_eq] at e
  have n := div_ne_zero (allDir_ne (a.inj.ne ij)) (scale_ne (a.inj.ne ij))
  rw [← h] at n
  exact ⟨mul_right_cancel₀ (right_ne_zero_of_mul n) (h.trans e.symm),left_ne_zero_of_mul n⟩
end Arc
end Oval
end CyclicTriples
