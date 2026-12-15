import StepRealize
import StepFrontier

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

theorem backward {d b : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (even : Even d) (hb : b ≤ d)
    (T : Finset (PG F)) (et : Even T.card)
    (ot : (oddSecants T).card=index d b (Fintype.card F)) :
    value d b (Fintype.card F) ≤ T.card := by
  have e := wide_le hd hq
  have sp := length_id (b:=b) hd hq
  have z := identity hd hq hb
  obtain ⟨low,eq⟩ := window hd hq hb
  have lt : d < T.card := by
    by_contra! bound
    have bad := (incidence T).trans (Nat.mul_le_mul_right _ bound)
    omega
  have len : d+2 ≤ T.card := by
    rw [Nat.even_iff] at even et
    omega
  by_contra! small
  by_cases short : T.card+d ≤ Fintype.card F+1
  · obtain ⟨lb,tight⟩ := sharp_range hd hq len short
    have ar := arcs T
    have k := tight (by omega)
    omega
  have lo : Fintype.card F+3 ≤ T.card+d := by
    rw [Nat.even_iff] at even et
    rw [Nat.odd_iff] at h
    omega
  have f := (frontier hd hq h T lo (by omega) (by omega)).1
  omega

theorem lower {d b : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (even : Even d) (hb : b ≤ d)
    (S : Finset (PG F)) (sz : S.card=index d b (Fintype.card F)) :
    value d b (Fintype.card F) ≤ (oddSecants S).card := by
  have ev : Even S.card := by
    have z := (window hd hq hb).2
    have u := wide_le hd hq
    rw [Nat.even_iff] at even ⊢
    rw [Nat.odd_iff] at h
    have p : (Fintype.card F+1-d)%2=0 := by omega
    have i : base d (Fintype.card F)%2=0 := by rw [base,Nat.mul_mod,p,mul_zero];decide
    omega
  exact backward hd hq h even hb (oddSecants S) (result_even h S) (by rw [inverse h ev,sz])

theorem minimum {d b : ℕ} (hd : 2 ≤ d) (hq : Wide d (Fintype.card F))
    (h : Odd (Fintype.card F)) (even : Even d) (hb : b ≤ d) :
    IsLeast {k : ℕ | ∃ S : Finset (PG F), S.card=index d b (Fintype.card F) ∧
      (oddSecants S).card=k} (value d b (Fintype.card F)) := by
  refine ⟨upper hd hq h even hb,?_⟩
  rintro _ ⟨S,s,rfl⟩
  exact lower hd hq h even hb S s

end Larger.Inverse

end OddSecants
