import StepOptimal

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

theorem separated {d b : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (hb : b ≤ d) (S : Finset (PG F))
    (sz : S.card=value d b (Fintype.card F)) (far : ¬ Close (d-1) S) :
    index d b (Fintype.card F) ≤ (oddSecants S).card := by
  have u := wide_le hd hq
  have len := length_id (b:=b) hd hq
  have k := identity hd hq hb
  by_cases z : b=0
  · have w := (window hd hq hb).2
    have i : index d b (Fintype.card F)=(d+1)*S.card := by
      rw [show S.card=Fintype.card F+1-d by omega]
      exact show index d b (Fintype.card F) = base d (Fintype.card F) by omega
    have e : S.card+d=Fintype.card F+1 := by omega
    rw [i]
    nlinarith [arcs S]
  have l : Fintype.card F+3 ≤ S.card+d := by omega
  have hi : S.card ≤ Fintype.card F+1+d := by omega
  have g : d*(Fintype.card F+1) < (oddSecants S).card := by
    by_contra! bad
    apply far
    apply reach hd hq (by omega) h S l hi
    rw [show d-1+1=d by omega]
    exact bad
  have v := (frontier hd hq h S l hi g).1
  omega

/-- Minimum after excluding all smaller distances from a conic. -/
theorem layer {d b : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (hb : b ≤ d) :
    IsLeast {k : ℕ | ∃ S : Finset (PG F), S.card=value d b (Fintype.card F) ∧
      ¬ Close (d-1) S ∧ (oddSecants S).card=k} (index d b (Fintype.card F)) := by
  constructor
  · obtain ⟨S,sz,t⟩ := attain hd hq h hb
    refine ⟨S,sz,?_,t⟩
    intro e
    have bad := close_le h e
    rw [show d-1+1=d by omega] at bad
    have w := (window hd hq hb).1
    omega
  rintro _ ⟨S,sz,far,rfl⟩
  exact separated hd hq h hb S sz far

theorem band {d b : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (hb : b ≤ d) (S : Finset (PG F))
    (sz : S.card=value d b (Fintype.card F)) :
    (oddSecants S).card < index d b (Fintype.card F) ↔ Close (d-1) S := by
  constructor
  · intro e
    by_contra bad
    exact Nat.not_lt_of_le (separated hd hq h hb S sz bad) e
  intro e
  have w := close_le h e
  rw [show d-1+1=d by omega] at w
  exact w.trans_lt (window hd hq hb).1

end Larger.Inverse

end OddSecants
