import ArcInduct
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open scoped Classical
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
variable (E : I → I → I → Prop) (L : I → Finset C) (d : C)

def MainList (R : Finset C) (i : I) := L i \ R
def LastList (R : Finset C) (i : I) := L i ∩ R

def Prepared (T : Finset I) (R : Finset C) (b : ℕ) : Prop :=
  0 < b ∧ (∀ i ∈ T, 2*b ≤ (LastList L R i).card) ∧
    (∀ i ∈ T, (links E T i).card ≤ b^2) ∧
      ∃ g, Good E (MainList L R) (univ \ T) g

def ListSolvable : Prop := ∃ f, Good E L univ f

include d in
theorem finish (rot : Rotate E) (dif : Distinct E) {T : Finset I} {R : Finset C} {b : ℕ}
    (p : Prepared E L T R b) : ListSolvable E L := by
  obtain ⟨pos,size,deg,g,ga,gb⟩ := p
  obtain ⟨f,fa,fb⟩ := reserve_colour E (LastList L R) d rot dif pos size deg
  let w := fun i => if i ∈ T then f i else g i
  have out : ∀ i, i ∉ T → i ∈ univ \ T := fun i hi => mem_sdiff.mpr ⟨mem_univ i,hi⟩
  have part : ∀ i, w i ∈ R ↔ i ∈ T := by
    intro i
    by_cases hi : i ∈ T
    · have h := (mem_inter.mp (fa i hi)).2
      simp [w,hi,h]
    · have h := (mem_sdiff.mp (ga i (out i hi))).2
      simp [w,hi,h]
  refine ⟨w,?_,?_⟩
  · intro i _
    by_cases hi : i ∈ T
    · simpa only [w,if_pos hi] using (mem_inter.mp (fa i hi)).1
    · simpa only [w,if_neg hi] using (mem_sdiff.mp (ga i (out i hi))).1
  · intro i _ j _ k _ e a c
    have ij : i ∈ T ↔ j ∈ T := by rw [←part i,←part j,a]
    have ik : i ∈ T ↔ k ∈ T := by rw [←part i,←part k,c]
    by_cases hi : i ∈ T
    · have hj := ij.mp hi
      have hk := ik.mp hi
      simp only [w,if_pos hi,if_pos hj,if_pos hk] at a c
      exact fb i hi j hj k hk e a c
    · have hj := mt ij.mpr hi
      have hk := mt ik.mpr hi
      simp only [w,if_neg hi,if_neg hj,if_neg hk] at a c
      exact gb i (out i hi) j (out j hj) k (out k hk) e a c

abbrev Site (n : ℕ) := Fin n × Fin n
variable {n : ℕ}

def area (i j k : Site n) : ℤ :=
  (↑j.1.val - (i.1.val : ℤ)) * (↑k.2.val - (i.2.val : ℤ)) -
  (↑j.2.val - (i.2.val : ℤ)) * (↑k.1.val - (i.1.val : ℤ))

def Triple (i j k : Site n) : Prop :=
  i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ area i j k = 0

theorem board_rotate : Rotate (@Triple n) := by
  rintro i j k ⟨a,b,c,h⟩
  refine ⟨c,a.symm,b.symm,?_⟩
  rw [show area j k i = area i j k by unfold area; ring]
  exact h

theorem board_distinct : Distinct (@Triple n) := fun _ _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩

include d in
theorem board_finish {T : Finset (Site n)} {R : Finset C} {b : ℕ}
    (A : Site n → Finset C) (p : Prepared Triple A T R b) :
    ∃ f : Site n → C, (∀ i, f i ∈ A i) ∧ ∀ i j k, Triple i j k → f i = f j → f i ≠ f k := by
  obtain ⟨f,u,v⟩ := finish Triple A d board_rotate board_distinct p
  exact ⟨f,fun i => u i (mem_univ _),
    fun i j k => v i (mem_univ i) j (mem_univ j) k (mem_univ k)⟩

end
end ArcColour
