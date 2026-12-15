import StepBounds
import StepExtend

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

theorem identity {d q b : ℕ} (hd : 2 ≤ d) (hq : Wide d q) (hb : b ≤ d) :
    index d b q + value d b q = (d+2)*(q+1-d) := by
  have x := (window hd hq hb).2
  unfold value
  unfold base at x
  nlinarith

theorem attain {d b : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (hb : b ≤ d) :
    ∃ S : Finset (PG F), S.card=value d b (Fintype.card F) ∧
      (oddSecants S).card=index d b (Fintype.card F) := by
  have w := identity hd hq hb
  have l := wide_le hd hq
  have eq : b+(d-b)=d := by omega
  have small : (b+(d-b))*(b+(d-b)+4) ≤ Fintype.card F := by
    rw [eq]
    unfold Wide at hq
    nlinarith
  obtain ⟨R,sz,c,cl⟩ := changes (odd_char h) small
  rw [eq] at sz
  have t := delta_size (conic F) R
  rw [conic_size,c,sz] at t
  have v : (conic F ∆ R).card = value d b (Fintype.card F) := by
    have := length_id (b:=b) hd hq
    omega
  refine ⟨conic F ∆ R,v,?_⟩
  have a := (exact_delta (odd_char h) R).2.mpr cl
  rw [sz,v] at a
  have z : Fintype.card F+1-d+d=Fintype.card F+1 := by omega
  have m : (d+2)*(Fintype.card F+1-d)+d*(d+2)=(d+2)*(Fintype.card F+1) := by
    rw [mul_comm d (d+2),← mul_add,z]
  omega

theorem upper {d b : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (even : Even d) (hb : b ≤ d) :
    ∃ S : Finset (PG F), S.card=index d b (Fintype.card F) ∧
      (oddSecants S).card=value d b (Fintype.card F) := by
  obtain ⟨C,c,t⟩ := attain hd hq h hb
  have ec : Even C.card := by
    have := length_id (b:=b) hd hq
    rw [Nat.even_iff] at even ⊢
    rw [Nat.odd_iff] at h
    omega
  exact ⟨oddSecants C,t,by rw [inverse h ec,c]⟩

end Larger.Inverse

end OddSecants
