import DivLoss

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
variable {D : Finset (PG F)}
variable {n : ℕ}

theorem coincidence {q w : ℕ} (od : Odd n) (oq : Odd q)
    (sz : w+n^2=(2*n+1)*q) : Even w ∧ (w*q)%4=(q+1)%4 := by
  rw [Nat.odd_iff] at od oq
  have m : n^2%4=1 := by
    rw [sq,Nat.mul_mod]
    rcases (show n%4=1 ∨ n%4=3 by omega) with e|e <;> rw [e]
  have t := congrArg (fun x : ℕ => x%4) sz
  dsimp only at t
  rw [Nat.mul_mod (2*n+1),show (2*n+1)%4=3 by omega] at t
  rw [Nat.even_iff,Nat.mul_mod w]
  rcases (show q%4=1 ∨ q%4=3 by omega) with hf|hf <;>
    rw [hf] at t ⊢ <;> omega

theorem order_weight {q w : ℕ} (hn : 3 ≤ n) (od : Odd n)
    (hq : Wide (2*n+2) q) (sz : w=(2*n+1)*q-n^2) :
    w+n^2=(2*n+1)*q ∧ w+n^2+n%2=q+1+2*n*q := by
  have l := wide_le (by omega) hq
  have m : n^2 ≤ (2*n+1)*q := by nlinarith
  have z := Nat.sub_add_cancel m
  rw [sz,z,Nat.odd_iff.mp od]
  exact ⟨rfl,by ring⟩

theorem divisor_low (hn : 3 ≤ n) (od : Odd n)
    (hq : Wide (2*n+2) (Fintype.card F)) (h : Odd (Fintype.card F))
    (S : Finset (PG F)) (sz : S.card=(2*n+1)*Fintype.card F-n^2) :
    Fintype.card F+1 ≤ (oddSecants S).card ∧
    ((oddSecants S).card < Fintype.card F+5 →
      ∃ A B : Finset (PG F), ∃ l, Exchange n A B l) := by
  obtain ⟨x,y⟩ := order_weight hn od hq sz
  obtain ⟨es,r⟩ := coincidence od h x
  have g := inverse_bound (d:=2*n) (a:=n) (by omega) (by omega) hq h (even_two_mul n) S es y
  refine ⟨by omega,?_⟩
  intro low
  have m := (even_mod S es).trans r
  obtain ⟨R,rc,k,_,w⟩ := extract (d:=2*n) (a:=n) (by omega) (by omega) hq
    h (even_two_mul n) S es y (by omega)
  exact exchange_of_level h hn od R rc k (by rwa [w])

end Larger.Inverse

end OddSecants
