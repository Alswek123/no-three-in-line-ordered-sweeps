import OddSharp
import Mathlib.Data.Finset.SymmDiff

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F]

/-- Each line is the point set of a nonzero homogeneous linear equation. -/
def IsLine (L : Finset (PG F)) : Prop :=
  ∃ u : Vec F, u ≠ 0 ∧ ∀ p : PG F, p ∈ L ↔ pairing u (rep p) = 0

def linePoints (l : PG F) := univ.filter (Inc l)

theorem mem_line {p l : PG F} : p ∈ linePoints l ↔ Inc l p := by
  simp [linePoints]

theorem is_line_iff {L : Finset (PG F)} : IsLine L ↔ ∃ l, linePoints l = L := by
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨normalize u,?_⟩
    ext p
    rw [mem_line,inc_normalize hu,h]
  rintro ⟨l,rfl⟩
  exact ⟨rep l,rep_ne l,fun _ => mem_line⟩

theorem equation_unique : Function.Injective (linePoints (F := F)) := by
  intro p q eq
  have same (x : PG F) : Inc p x ↔ Inc q x := by rw [← mem_line,← mem_line,eq]
  have cases' (x : PG F) : x = infinity F ∨ ∃ l, affine l = x := by
    have hx := mem_univ x
    rw [← all_lines,mem_insert,mem_image] at hx
    simpa using hx
  rcases cases' p with rfl|⟨l,rfl⟩ <;> rcases cases' q with rfl|⟨r,rfl⟩
  · rfl
  · obtain ⟨x,hx⟩ := aff_point r
    exact False.elim (infinity_inl x ((same _).mpr hx))
  · obtain ⟨x,hx⟩ := aff_point l
    exact False.elim (infinity_inl x ((same _).mp hx))
  have h : l.1 = r.1 := (affine_inf l r.1).mp ((same _).mpr (by simp))
  obtain ⟨v,hv⟩ := aff_point l
  have hr := (same _).mp hv
  rw [affine_inc,h] at hv
  exact congrArg affine (Prod.ext h (hv.symm.trans ((affine_inc r _).mp hr)))

/-- Iterated set symmetric difference, with the empty set as identity. -/
def sumLines (R : Finset (Finset (PG F))) : Finset (PG F) := R.fold (· ∆ ·) ∅ id

theorem duality (S : Finset (PG F)) :
    sumLines (S.image linePoints) = oddSecants S := by
  induction S using Finset.induction_on with
  | empty =>
    ext p
    simp [sumLines,oddSecants,multiplicity]
  | @insert l S h ih =>
    have n : linePoints l ∉ S.image linePoints := by
      intro e
      obtain ⟨k,hk,hkl⟩ := mem_image.mp e
      exact h (equation_unique hkl ▸ hk)
    rw [image_insert,sumLines,fold_insert n,id_eq,← sumLines,ih]
    ext p
    rw [mem_symmDiff,mem_line,inc_swap]
    by_cases e : Inc p l
    · have f : l ∉ S.filter (Inc p) := fun hh => h (mem_filter.mp hh).1
      simp [oddSecants,multiplicity,filter_insert,e,f,card_insert_of_not_mem,Nat.odd_add_one]
    simp [oddSecants,multiplicity,filter_insert,e]

theorem coordinates (R : Finset (Finset (PG F))) (ok : ∀ L ∈ R, IsLine L) :
    ∃ S : Finset (PG F), S.image linePoints = R ∧ S.card = R.card := by
  let S := univ.filter fun l : PG F => linePoints l ∈ R
  have e : S.image linePoints = R := by
    ext L
    constructor
    · intro h
      obtain ⟨l,hl,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hl).2
    intro h
    obtain ⟨l,rfl⟩ := is_line_iff.mp (ok _ h)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact ⟨S,e,by rw [← e,card_image_of_injective _ equation_unique]⟩

end OddSecants
