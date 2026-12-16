import CyclicBase

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


namespace Row
variable {F : Type*} [Field F] [Fintype F]

def Free (f : F → F) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (i,f i) (j,f j) (k,f k) ≠ 0

def s (f : F → F) (i j : F) := (f j - f i)/(j-i)
variable {f : F → F}
omit [Fintype F] in
theorem sec_flip (f : F → F) (i j : F) : s f j i = s f i j := by
  unfold s
  rw [← neg_sub j i,← neg_sub (f j) (f i),neg_div_neg_eq]

omit [Fintype F] in
theorem sec_spec {i j : F} (f : F → F) (ij : i ≠ j) :
    s f i j * (j-i) = f j-f i := div_mul_cancel₀ _ (sub_ne_zero.mpr ij.symm)

namespace Free
variable (a : Free f)
include a

theorem distinct (i : F) : Set.InjOn (s f i) (↑(univ.erase i) : Set F) := by
  intro j hj k hk e
  have ji := (mem_erase.mp hj).1
  have ki := (mem_erase.mp hk).1
  by_contra jk
  apply a i j k ji.symm ki.symm jk
  rw [s,s,div_eq_div_iff (sub_ne_zero.mpr ji) (sub_ne_zero.mpr ki)] at e
  change (j-i)*(f k-f i)-(f j-f i)*(k-i) = 0
  linear_combination -e

theorem missing (i : F) : ∃ d : F, univ.erase d = (univ.erase i).image (s f i) := by
  let S := (univ.erase i).image (s f i)
  have size : S.card = Fintype.card F - 1 := by
    unfold S
    rw [card_image_of_injOn (a.distinct i),card_erase_of_mem (mem_univ i),card_univ]
  have h : (univ \ S).card = 1 := by
    rw [card_sdiff (subset_univ _),card_univ,size]
    have := Fintype.card_pos (α:=F)
    omega
  obtain ⟨d,hd⟩ := card_eq_one.mp h
  refine ⟨d,?_⟩
  change univ.erase d = S
  ext k
  have e := Finset.ext_iff.mp hd k
  simp at e ⊢
  rw [e.symm,not_not]

def tangent (i : F) := (a.missing i).choose
theorem gap (i : F) : univ.erase (a.tangent i) = (univ.erase i).image (s f i) :=
  (a.missing i).choose_spec

theorem misses {i j : F} (ij : i ≠ j) : a.tangent i ≠ s f i j := by
  have b : s f i j ∈ univ.erase (a.tangent i) := by
    rw [a.gap]
    exact mem_image_of_mem _ (by simp [ij.symm])
  exact (mem_erase.mp b).1.symm

theorem run {i j : F} (ij : i ≠ j) :
    (a.tangent i - s f i j) * ∏ k ∈ (univ.erase i).erase j, (s f i k - s f i j) =
      ∏ t ∈ univ.erase (s f i j), (t - s f i j) := by
  let S := (univ.erase i).erase j
  let d := s f i
  have hj : j ∈ univ.erase i := by simp [ij.symm]
  have tn : a.tangent i ∉ (univ.erase i).image d := by
    unfold d
    rw [← a.gap]
    simp
  have e : univ.erase (d j) = insert (a.tangent i) (S.image d) := by
    ext r
    have h : r ≠ a.tangent i ↔ r ∈ (univ.erase i).image d := by
      unfold d
      rw [← a.gap]
      simp
    by_cases g : r = a.tangent i
    · subst r
      have ne : a.tangent i ≠ d j := a.misses ij
      simp [ne]
    rw [mem_erase,mem_insert,or_iff_right g,and_iff_left (mem_univ r)]
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (h.mp g)
    constructor
    · intro n
      exact mem_image_of_mem d (mem_erase.mpr ⟨fun p => n (congrArg d p),hk⟩)
    intro y p
    obtain ⟨l,hl,el⟩ := mem_image.mp y
    exact (mem_erase.mp hl).1 (a.distinct i (mem_erase.mp hl).2 hj (el.trans p))
  have ss : S ⊆ univ.erase i := erase_subset _ _
  change _ = ∏ t ∈ univ.erase (d j), (t-d j)
  rw [e,prod_insert (fun h => tn (image_subset_image ss h)),prod_image ((a.distinct i).mono ss)]
end Free

end Row

end CyclicTriples
