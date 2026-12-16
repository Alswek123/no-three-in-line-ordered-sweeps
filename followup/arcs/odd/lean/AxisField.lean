import FlankProject

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R S : Finset (PG F)}
variable {d j k u v w n y h a b c e : ℕ}

/-- The secant through 0 and the infinite point of the parabola. -/
def zeroAxis (F : Type*) [Field F] : PG F := affine (none,0)
def poleAt (z : F) : PG F := .inl (0,-z)
def chordLine (s t : F) : PG F := affine (some (s+t),-(s*t))

omit [Fintype F] in
theorem axis_par (t : F) : Inc (zeroAxis F) (parab t) ↔ t=0 := by
  simp [zeroAxis,parab,intercept]

omit [Fintype F] in
theorem axis_inf (F : Type*) [Field F] : Inc (zeroAxis F) (.inr none) := by
  simp [zeroAxis]

theorem axis_sec (F : Type*) [Field F] [Fintype F] :
    multiplicity (conic F) (zeroAxis F)=2 := by
  rw [conic_mult,if_pos (axis_inf _)]
  have s : (univ.filter (fun x : F => Inc (zeroAxis F) (parab x)))={0} := by
    ext x
    simp [axis_par]
  rw [s,card_singleton]

omit [Fintype F] in
theorem chord_left (s t : F) : Inc (chordLine s t) (parab s) := by
  simp [chordLine,parab,intercept]
  ring

omit [Fintype F] in
theorem chord_right (s t : F) : Inc (chordLine s t) (parab t) := by
  simp [chordLine,parab,intercept]
  ring

omit [Fintype F] in
theorem pole_inj : Function.Injective (poleAt (F:=F)) := by
  intro s t e
  simpa [poleAt] using e

theorem chord_hit (s t : F) :
    axisPoint (zeroAxis F) (chordLine s t)=poleAt (s*t) := by
  have ne : zeroAxis F ≠ chordLine s t := by
    intro e
    have i := axis_inf F
    rw [e] at i
    simp [chordLine] at i
  symm
  apply axis_eq ne
  · simp [poleAt,mem_line,zeroAxis,intercept]
  simp [poleAt,mem_line,chordLine,intercept]

theorem join_eq {p q l x : PG F} (ne : p ≠ q) (hp : Inc l p) (hq : Inc l q)
    (hpx : Inc x p) (hqx : Inc x q) : l=x := by
  have ep := mem_line.mpr (inc_swap.mp hp)
  have eq := mem_line.mpr (inc_swap.mp hq)
  exact (axis_eq ne ep eq).trans
    (axis_eq ne (mem_line.mpr (inc_swap.mp hpx)) (mem_line.mpr (inc_swap.mp hqx))).symm

end Larger.Inverse

end OddSecants
