import OddContradiction
import Mathlib.FieldTheory.RatFunc.Basic

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

variable {F ι : Type*} [Field F]

/-- None denotes the vertical direction, some m the direction of slope m. -/
def intercept (t : Option F) (p : F × F) : F :=
  match t with
  | none => p.1
  | some m => p.2 - m*p.1

theorem shared_direction (p r : F × F) : ∃ t, intercept t p = intercept t r := by
  by_cases h : p.1 = r.1
  · exact ⟨none,h⟩
  refine ⟨some ((p.2-r.2)/(p.1-r.1)),?_⟩
  simp only [intercept]
  have e := div_mul_cancel₀ (p.2-r.2) (sub_ne_zero.mpr h)
  linear_combination -e

/-- Embed F into an extension with an extra direction. -/
structure Shift (F K : Type*) [Field F] [Field K] where
  f : F →+* K
  u : K
  fresh : ∀ a : F, u ≠ f a

def genericShift (F : Type*) [Field F] : Shift F (RatFunc F) where
  f := (algebraMap F[X] (RatFunc F)).comp C
  u := algebraMap F[X] (RatFunc F) X
  fresh a h := X_ne_C a (RatFunc.algebraMap_injective F h)

namespace Shift
variable (s : Shift F K)

def alpha : Option F → K
  | none => 0
  | some m => (s.u-s.f m)⁻¹

def beta : Option F → F → K
  | none,b => s.f b
  | some m,b => s.f b / (s.u-s.f m)

theorem nonzero (m : F) : s.u - s.f m ≠ 0 := sub_ne_zero.mpr (s.fresh m)

theorem alpha_inj : Function.Injective s.alpha := by
  rintro (_|x) (_|y) h
  · rfl
  · exact False.elim ((inv_ne_zero (s.nonzero y)) h.symm)
  · exact False.elim ((inv_ne_zero (s.nonzero x)) h)
  · simp only [alpha,inv_inj,sub_right_inj] at h
    rw [s.f.injective h]

theorem beta_inj (d : Option F) : Function.Injective (s.beta d) := by
  cases d with
  | none => exact s.f.injective
  | some m => exact fun _ _ h => s.f.injective ((div_left_inj' (s.nonzero m)).mp h)

def slope (p : F × F) := s.f p.2 - s.u*s.f p.1

theorem slope_inj : Function.Injective s.slope := by
  intro p r h
  unfold slope at h
  by_cases e : p.1 = r.1
  · rw [e] at h
    exact Prod.ext e (s.f.injective (sub_left_inj.mp h))
  apply False.elim
  apply s.fresh ((p.2-r.2)/(p.1-r.1))
  rw [map_div₀,map_sub,map_sub,eq_div_iff (sub_ne_zero.mpr (s.f.injective.ne e))]
  linear_combination -h

def graph (p : F × F) : K[X] := C (s.slope p) * X + C (s.f p.1)

theorem on_graph (p : F × F) (d : Option F) :
    (s.graph p).eval (s.alpha d) = s.beta d (intercept d p) := by
  cases d with
  | none => simp [graph,alpha,beta,intercept]
  | some m =>
    simp only [graph,alpha,beta,intercept,slope,eval_add,eval_mul,eval_X,eval_C,map_sub,map_mul]
    field_simp [s.nonzero m]
    ring

def graphs (v : ι → F × F) (hv : Function.Injective v) : Graphs ι K where
  line i := s.graph (v i)
  small i := by
    rw [graph,natDegree_add_C]
    simpa only [pow_one] using natDegree_C_mul_X_pow_le (s.slope (v i)) 1
  sep {i j} ne := by
    have h := sub_ne_zero.mpr ((s.slope_inj.comp hv).ne ne)
    change s.slope (v i) - s.slope (v j) ≠ 0 at h
    rw [graph,graph,add_sub_add_comm,← sub_mul,← map_sub,← map_sub,natDegree_add_C,
      natDegree_C_mul_X _ h]

variable [Fintype F] [Fintype ι]

def pencil (v : ι → F × F) (hv : Function.Injective v)
    (hm : Fintype.card ι = Fintype.card F + 2) : Pencil ι K where
  L := s.graphs v hv
  A := univ.image s.alpha
  count := by rw [card_image_of_injective _ s.alpha_inj,card_univ,Fintype.card_option,hm]
  meet {i j} _ := by
    obtain ⟨t,ht⟩ := shared_direction (v i) (v j)
    refine ⟨s.alpha t,mem_image_of_mem _ (mem_univ t),?_⟩
    change (s.graph (v i)).eval (s.alpha t) = (s.graph (v j)).eval (s.alpha t)
    rw [s.on_graph,s.on_graph,ht]

end Shift

end OddSecants
