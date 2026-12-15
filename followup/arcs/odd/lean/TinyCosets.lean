import TinyRoots

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}
variable {a c d e r : PG F}

variable {A B D : Finset F}

def space (A : Finset F) := univ \ insert 0 (A.image Neg.neg)

theorem Avoid.translated (h : Avoid A B D) (hq : Fintype.card F=7)
    {y : F} (hy : y ∈ B) :
    D.image (fun z => y*z) = space A := by
  have n : y ≠ 0 := by rintro rfl;exact h.nb hy
  have m : 0 ∉ A.image Neg.neg := by simpa using h.na
  apply eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    have k : z ≠ 0 := by rintro rfl;exact h.nd hz
    apply mem_sdiff.mpr
    refine ⟨mem_univ _,?_⟩
    intro s
    rcases mem_insert.mp s with r|r
    · exact mul_ne_zero n k r
    obtain ⟨x,hx,ex⟩ := mem_image.mp r
    exact h.miss x hx y hy z hz (by linear_combination -ex)
  rw [space,card_sdiff (subset_univ _),card_insert_of_not_mem m,
    card_image_of_injective _ neg_injective,card_univ,hq,h.a,
    card_image_of_injective _ (fun _ _ => mul_left_cancel₀ n),h.d]

omit [Fintype F] in
theorem Avoid.swap (h : Avoid A B D) : Avoid A D B :=
  ⟨h.a,h.d,h.b,h.na,h.nd,h.nb,fun x hx y hy z hz => by
    rw [mul_comm];exact h.miss x hx z hz y hy⟩

theorem Avoid.rootB (h : Avoid A B D) (hq : Fintype.card F=7) (hb : 1 ∈ B) :
    B = roots F := by
  apply eq_of_subset_of_card_le
  · intro y hy
    have n : y ≠ 0 := by rintro rfl;exact h.nb hy
    have nz : (∏ z ∈ D,z) ≠ 0 := prod_ne_zero_iff.mpr
      fun z hz => by rintro rfl;exact h.nd hz
    have e := (h.translated hq hy).trans (h.translated hq hb).symm
    have p := congrArg (fun U : Finset F => ∏ z ∈ U,z) e
    simp only [one_mul,image_id',prod_image (show Function.Injective (fun z => y*z) from
      fun _ _ => mul_left_cancel₀ n).injOn,prod_mul_distrib,prod_const,h.d] at p
    apply mem_roots.mpr
    apply mul_right_cancel₀ nz
    rw [one_mul]
    rw [prod_mul_distrib,prod_const,h.d] at p
    exact p
  rw [h.b]
  exact roots_le _

theorem Avoid.standard (h : Avoid A B D) (hq : Fintype.card F=7) (hb : 1 ∈ B) (hd : 1 ∈ D) :
    A = roots F ∧ B = roots F ∧ D = roots F := by
  have b := h.rootB hq hb
  have d := h.swap.rootB hq hd
  refine ⟨?_,b,d⟩
  have e := (h.translated hq hb).symm
  rw [d,(rooted hq).translated hq (by simp : (1:F) ∈ roots F)] at e
  apply eq_of_subset_of_card_le
  · intro x hx
    have nz : x ≠ 0 := fun w => h.na (w ▸ hx)
    have p : -x ∉ space A := by
      exact fun k => (mem_sdiff.mp k).2 (mem_insert_of_mem (mem_image_of_mem _ hx))
    rw [e] at p
    simpa [space,nz,neg_inj] using p
  rw [h.a,(roots7 hq).2]

end Small

end OddSecants
