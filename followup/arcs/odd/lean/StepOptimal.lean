import StepLower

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

def Pattern (d b : ℕ) (S : Finset (PG F)) : Prop :=
  if b=0 then Arc S else
    ∃ T : Projectivity F, (conic F ∆ S.image T.act).card=d ∧
      Clean (conic F ∆ S.image T.act)

theorem pattern {d b : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (hb : b ≤ d) (S : Finset (PG F))
    (sz : S.card=value d b (Fintype.card F)) :
    (oddSecants S).card=index d b (Fintype.card F) ↔ Pattern d b S := by
  have le := wide_le hd hq
  have len := length_id (b:=b) hd hq
  have w := window hd hq hb
  have k := identity hd hq hb
  unfold Pattern
  split
  next z =>
    rw [← arc_eq]
    have e : S.card+d=Fintype.card F+1 := by omega
    have i : index d b (Fintype.card F)=(d+1)*S.card := by
      rw [show S.card=Fintype.card F+1-d by omega]
      exact show index d b (Fintype.card F) = base d (Fintype.card F) by omega
    rw [i]
    have a : S.card*(Fintype.card F+2)=(d+1)*S.card+S.card^2 := by nlinarith
    omega
  next z =>
    constructor
    · intro eq
      exact (frontier hd hq h S (by omega) (by omega) (by omega)).2.mp (by omega)
    rintro ⟨T,t,c⟩
    have e := (by_distance (odd_char h) (S.image T.act)).2.mpr c
    rw [t,T.invariant,card_image_of_injective _ T.act_inj] at e
    have m : (d+2)*(Fintype.card F+1-d)+d*(d+2)=(d+2)*(Fintype.card F+1) := by
      rw [mul_comm d (d+2),← mul_add,show Fintype.card F+1-d+d=Fintype.card F+1 by omega]
    omega

theorem optimal {d b : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (even : Even d) (hb : b ≤ d) (S : Finset (PG F)) :
    (S.card=index d b (Fintype.card F) ∧ (oddSecants S).card=value d b (Fintype.card F)) ↔
      ∃ A : Finset (PG F), A.card=value d b (Fintype.card F) ∧
        Pattern d b A ∧ S=oddSecants A := by
  constructor
  · rintro ⟨sz,eq⟩
    obtain ⟨T,_,t⟩ := attain hd hq h hb
    have es : Even S.card := by rw [sz,← t];exact result_even h T
    exact ⟨oddSecants S,eq,(pattern hd hq h hb _ eq).mp (by rw [inverse h es,sz]),
      (inverse h es).symm⟩
  rintro ⟨A,k,t,rfl⟩
  have ea : Even A.card := by
    have := length_id (b:=b) hd hq
    rw [Nat.even_iff] at even ⊢
    rw [Nat.odd_iff] at h
    omega
  exact ⟨(pattern hd hq h hb A k).mpr t,by rw [inverse h ea,k]⟩

end Larger.Inverse

end OddSecants
