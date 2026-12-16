import RankNorm
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! From the real determinant to a single residue.
No division of the supplied weights enters this argument. -/
namespace Board.Rank
noncomputable section
open Finset Matrix

abbrev P : ℕ := 10007
abbrev R := ZMod P

def red (z : Z) : R := z.x + z.y * (178:R) + z.z * (178:R)^2

theorem red_mul (a b : Z) : red (a.mul b) = red a * red b := by
  have h : (178:R)^3 + 12*178^2 + 24*178 - 18 = 0 := by decide +kernel
  simp only [red,Z.mul,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
  linear_combination (-((a.y:R)*b.z+a.z*b.y) + (12-(178:R))*a.z*b.z)*h

variable {r : Root}
def Rel (r : Root) (x : ℝ) (v : R) := ∃ a, ev r a = x ∧ red a = v

theorem Rel.cast (n : ℤ) : Rel r n n := by
  exact ⟨Z.of n,ev_of r n,by simp [red,Z.of]⟩

theorem Rel.one : Rel r 1 1 := by simpa using Rel.cast (r:=r) 1
theorem Rel.zero : Rel r 0 0 := by simpa using Rel.cast (r:=r) 0

variable {x y : ℝ} {u v : R}

theorem Rel.add (a : Rel r x u) (b : Rel r y v) : Rel r (x+y) (u+v) := by
  obtain ⟨q,rfl,rfl⟩ := a
  obtain ⟨p,rfl,rfl⟩ := b
  refine ⟨q.plus p,ev_plus _ _ _,?_⟩
  simp only [red,Z.plus,Int.cast_add]
  ring

theorem Rel.mul (a : Rel r x u) (b : Rel r y v) : Rel r (x*y) (u*v) := by
  obtain ⟨q,rfl,rfl⟩ := a
  obtain ⟨p,rfl,rfl⟩ := b
  exact ⟨q.mul p,ev_mul _ _ _,red_mul _ _⟩

theorem Rel.zero_of (a : Rel r x u) (e : x = 0) : u = 0 := by
  obtain ⟨⟨b,c,d⟩,rfl,rfl⟩ := a
  obtain ⟨rfl,rfl,rfl⟩ := faithful r b c d e
  simp [red]

variable {I : Type} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem Rel.prod {f : I → ℝ} {g : I → R} (h : ∀ i, Rel r (f i) (g i)) (s : Finset I) :
    Rel r (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Rel.one
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact (h a).mul ih

omit [Fintype I] in
theorem Rel.sum {f : I → ℝ} {g : I → R} (h : ∀ i, Rel r (f i) (g i)) (s : Finset I) :
    Rel r (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Rel.zero
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a).add ih

theorem Rel.det {M : Matrix I I ℝ} {N : Matrix I I R} (h : ∀ i j, Rel r (M i j) (N i j)) :
    Rel r M.det N.det := by
  rw [det_apply',det_apply']
  apply Rel.sum
  intro σ
  exact (Rel.cast (Equiv.Perm.sign σ : ℤ)).mul (Rel.prod (fun i => h (σ i) i) univ)

theorem specialize {M : Matrix I I ℝ} {N : Matrix I I R} (h : ∀ i j, Rel r (M i j) (N i j))
    (ok : N.det ≠ 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (fun e => ok ((Rel.det h).zero_of e))

end
end Board.Rank
