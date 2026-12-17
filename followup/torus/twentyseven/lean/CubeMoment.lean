import CubeFine

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

variable {m : ℕ} {c s δ : F}

theorem cycle_sum {U : Type} [AddCommMonoid U] (f : F → U) (x : F) :
    f (x+1)+f (x-1)+f x = ∑ y, f y := by
  rw [← plusSum f x,fsum,add_zero,← sub_eq_add_neg]
  ac_rfl

namespace Block
variable (A : Block S c δ)

def singleP (s : F) := A.part s (A.middle s)
def totalP (s : F) : D := ∑ y, A.part s y
theorem part_add (s : F) :
    A.part s (A.plus s) + A.part s (A.minus s) + A.singleP s = A.totalP s :=
  cycle_sum (A.part s) (A.middle s)

theorem total_eq (a : A.a = 1) (s : F) : A.totalP s = -1 + E (A.N + s*A.g) := by
  unfold totalP part
  rw [sum_sub_distrib,← mul_sum,A.sum_x,A.sum_y,a,i1,mul_neg,e_mul,map_add]
  ring

theorem weight (a : A.a = 1) (θ : F → F) (e : ∀ s, PairAt A s (θ s)) :
    (∑ s, A.singleP s) = 1 - E (A.N+A.H+∑ s, s*θ s) := by
  have hi : (∑ s, A.singleP s) + E (∑ s, s*θ s) =
      2*(∑ y, (A.X y:D)) - 3*(A.X A.b:D) := by
    rw [map_sum,← cycle_sum (fun y => (A.X y:D)) A.b]
    simp_rw [← e_mul,← A.step (e _)]
    have l : A.b-1-1 = A.b+1 := by fring
    have r : A.b+1+1 = A.b-1 := by fring
    simp only [fsum,singleP,part,plus,minus,middle,a,one_mul,i_neg,i1,i0,sub_zero,sub_neg_eq_add,
      sub_add_cancel,add_sub_cancel_right,l,r]
    ring
  have k : (A.X A.b:F) = A.H - 1 := by
    rw [A.cast_X,H,a]
    fring
  have j : E (A.N+A.N) = -E A.N := by
    rw [show A.N+A.N = -A.N by fring,map_neg]
  rw [map_add] at j
  rw [A.sum_x,a,i1,← e_cast,k,map_sub,e_one] at hi
  rw [map_add,map_add]
  linear_combination hi+j

end Block

end Cube27
