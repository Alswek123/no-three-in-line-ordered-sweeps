import WinClause
import WinProtect

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Positive factors as linear maps on kernels. -/
variable {E V : Type*} [DecidableEq V] {D : ℕ} {A : E → Finset V} {s : E → ℝ}

abbrev Oper (V : Type*) := Kernel V →ₗ[ℝ] Kernel V

def Safe (A : E → Finset V) (s : E → ℝ) (k : ℕ) (P : Oper V) : Prop :=
  ∀ ⦃d : ℕ⦄ ⦃W : Kernel V⦄, OK A s (d+k) W → OK A s d (P W)

variable {P Q : Oper V} {k l : ℕ}

theorem Safe.weaken (hp : Safe A s k P) (h : k ≤ l) : Safe A s l P := by
  intro d W hw
  exact hp (hw.lower (by omega))

theorem Safe.add (hp : Safe A s k P) (hq : Safe A s k Q) : Safe A s k (P+Q) :=
  by
    intro d W hw
    exact (hp hw).add (hq hw)

theorem Safe.scale (hp : Safe A s k P) {r : ℝ} (hr : 0 ≤ r) : Safe A s k (r • P) :=
  by
    intro d W hw
    exact (hp hw).scale hr

theorem Safe.comp (hp : Safe A s k P) (hq : Safe A s l Q) : Safe A s (k+l) (P.comp Q) := by
  intro d W hw
  exact hp (hq (hw.lower (by omega)))

theorem Safe.id (A : E → Finset V) (s : E → ℝ) (k : ℕ) :
    Safe A s k (LinearMap.id : Oper V) := by
  intro d W hw
  exact hw.lower (by omega)

theorem Safe.zero (A : E → Finset V) (s : E → ℝ) (k : ℕ) :
    Safe A s k (0 : Oper V) := by
  simpa using (Safe.id A s k).scale (r:=0) le_rfl

theorem Safe.sum {J : Type*} {f : J → Oper V} {U : Finset J}
    (h : ∀ j ∈ U, Safe A s k (f j)) : Safe A s k (∑ j ∈ U, f j) := by
  classical
  induction U using Finset.induction_on with
  | empty => rw [sum_empty]; exact Safe.zero A s k
  | @insert i T hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

def indicator (Y : Finset V) (b : ℝ) : Oper V where
  toFun := hit Y b
  map_add' := by
    intro W U
    ext T
    simp only [hit,Pi.add_apply]
    ring
  map_smul' := by
    intro r W
    ext T
    simp only [hit, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

theorem Safe.ind (Y : Finset V) (b : ℝ) (hb : b*b=1) (hy : Y.card ≤ k) :
    Safe A s k (indicator Y b) := by
  intro d W hw
  exact hw.tick hb (by omega)

def cap (X Y Z : Finset V) (a b c : ℝ) : Oper V :=
  (2:ℝ) • (LinearMap.id : Oper V) - indicator X a - indicator Y b - indicator Z c

theorem Safe.clause {X Y Z : Finset V} {a b c : ℝ} (i : E) (he : A i = X ∆ Y ∆ Z)
    (hs : s i = -(a*b*c)) (ha : a*a=1) (hb : b*b=1) (hc : c*c=1)
    (hcst : X.card + Y.card + Z.card ≤ k) :
    Safe A s k (cap X Y Z a b c) := by
  intro d W hw
  exact hw.capacity i he hs ha hb hc (by omega)

def quadratic {I : Type} (T : Finset I) (X : I → Finset V) (c : I → ℝ) :
    Kernel V →ₗ[ℝ] ℝ where
  toFun := form T X c
  map_add' := form_add T X c
  map_smul' := form_smul T X c

end Bundles
end Reveal
