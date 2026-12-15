import StepEdge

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

theorem decode {d D : ℕ} (hd : 2 ≤ d) (ran : d+2 ≤ D)
    (hq : Wide D (Fintype.card F)) (h : Odd (Fintype.card F))
    (even : Even d) (S : Finset (PG F)) (he : Even S.card)
    (hi : (oddSecants S).card ≤ Fintype.card F+1+D)
    (lo : d*Fintype.card F < S.card)
    (up : S.card ≤ (d+1)*(Fintype.card F+1)) :
    ∃ R : Finset (PG F), R.card=d ∧
      (conic F ∆ R).card=(oddSecants S).card ∧
      (oddSecants (conic F ∆ R)).card=S.card := by
  have t := locate hd ran hq h even (oddSecants S) (result_even h S) hi
  rw [inverse h he] at t
  obtain ⟨T,e⟩ := t lo up
  refine ⟨conic F ∆ (oddSecants S).image T.act,e,?_⟩
  rw [symmDiff_symmDiff_cancel_left,card_image_of_injective _ T.act_inj,
    T.invariant,inverse h he]
  exact ⟨rfl,rfl⟩

theorem extract {d a : ℕ} (hd : 2 ≤ d) (ha : a ≤ d)
    (hq : Wide (d+2) (Fintype.card F)) (h : Odd (Fintype.card F))
    (even : Even d) (S : Finset (PG F)) (he : Even S.card)
    (sz : S.card+a^2+a%2=Fintype.card F+1+d*Fintype.card F)
    (hi : (oddSecants S).card+2*a ≤ Fintype.card F+1+d) :
    ∃ R : Finset (PG F), R.card=d ∧ (conic F ∩ R).card=a ∧
      (conic F ∆ R).card=(oddSecants S).card ∧
      (oddSecants (conic F ∆ R)).card=S.card := by
  have e : a^2+a%2 < Fintype.card F+1 := by
    unfold Wide at hq
    nlinarith [show a%2 ≤ 1 by omega]
  obtain ⟨R,r,n,o⟩ := decode hd (le_refl _) hq h even S he (by omega)
    (by omega) (by rw [add_mul,one_mul,mul_add,mul_one];omega)
  refine ⟨R,r,?_,n,o⟩
  have u := delta_size (conic F) R
  rw [n,r,conic_size] at u
  have k := quadratic h R (by rw [r];exact even)
  rw [o,r] at k
  apply le_antisymm _ (by omega)
  apply Nat.le_of_not_lt
  intro bad
  have t : a+1 ≤ (conic F ∩ R).card := by omega
  have i := Nat.pow_le_pow_left t 2
  by_cases z : a=0
  · subst a
    norm_num at sz i
    omega
  nlinarith only [k,sz,i,Nat.zero_le ((conic F ∩ R).card%2),show a%2 ≤ 1 by omega,
    show 1 ≤ a by omega]

theorem inverse_bound {d a : ℕ} (hd : 2 ≤ d) (ha : a ≤ d)
    (hq : Wide (d+2) (Fintype.card F)) (h : Odd (Fintype.card F))
    (even : Even d) (S : Finset (PG F)) (he : Even S.card)
    (sz : S.card+a^2+a%2=Fintype.card F+1+d*Fintype.card F) :
    Fintype.card F+1+d ≤ (oddSecants S).card+2*a := by
  by_contra! bad
  obtain ⟨R,r,k,n,_⟩ := extract hd ha hq h even S he sz bad.le
  have u := delta_size (conic F) R
  rw [n,k,r,conic_size] at u
  omega

end Larger.Inverse

end OddSecants
