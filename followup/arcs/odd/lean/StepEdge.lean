import StepDichotomy
import StepTopBuild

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

theorem gap {d D : ℕ} (hd : 2 ≤ d) (ran : d+2 ≤ D) (hq : Wide D (Fintype.card F))
    (h : Odd (Fintype.card F)) (even : Even d) (S : Finset (PG F)) (he : Even S.card)
    (lo : d*Fintype.card F < S.card) (up : S.card ≤ (d+1)*(Fintype.card F+1))
    (bad : S.card+d*(d+3)<(d+1)*(Fintype.card F+1) ∨ (d+1)*Fintype.card F+1<S.card) :
    Fintype.card F+1+D < (oddSecants S).card := by
  by_contra! b
  have e := borders hd ran hq h even (oddSecants S) (result_even h S) b
  rw [inverse h he] at e
  obtain ⟨x,y,_⟩ := e lo up
  omega

theorem top {d j : ℕ} (hd : 2 ≤ d) (even : Even d) (hj : j ≤ 2)
    (h : Odd (Fintype.card F)) (hq : Wide (d+2) (Fintype.card F)) :
    IsLeast {k : ℕ | ∃ S : Finset (PG F),
      S.card = (d+1)*Fintype.card F+1-2*j ∧ (oddSecants S).card=k}
        (Fintype.card F+1+d-2*j) := by
  have u := wide_le (show 2 ≤ d+2 by omega) hq
  obtain ⟨T,t,e⟩ := top_build hd even hj h (by omega)
  have et : Even T.card := by
    rw [Nat.even_iff] at even ⊢
    rw [Nat.odd_iff] at h
    omega
  rw [add_mul d 1,one_mul]
  have g : (oddSecants T).card=d*Fintype.card F+Fintype.card F+1-2*j := by omega
  constructor
  · exact ⟨oddSecants T,g,by rw [inverse h et];omega⟩
  rintro k ⟨S,sz,rfl⟩
  have es : Even S.card := by rw [sz,← g];exact result_even h T
  by_contra! small
  have hi : (oddSecants S).card ≤ Fintype.card F+1+(d+2) := by omega
  have z := borders hd (le_refl _) hq h even (oddSecants S) (result_even h S) hi
  rw [inverse h es] at z
  have a := (z (by omega) (by nlinarith)).2.2.1
  omega

end Larger.Inverse

end OddSecants
