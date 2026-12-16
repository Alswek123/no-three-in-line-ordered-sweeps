import BandMinimum
import SplitMixed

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

def fallback (k j : ℕ) := k+(j+k)%2

theorem fallback_set (hd : (2*k+3)^2 < d) (even : Even d)
    (lo : 2*d*k ≤ 2*j+3*k^2+1) (hi : 2*j+3*(k+1)^2+1 < 2*(k+1)*d)
    (h : Odd (Fintype.card F)) (hq : Wide (d+2) (Fintype.card F)) :
    ∃ S : Finset (PG F), S.card+2*j=Fintype.card F+1+d*Fintype.card F ∧
      (oddSecants S).card+2*fallback k j=Fintype.card F+1+d := by
  cases k with
  | zero =>
    have z : j ≤ d := by nlinarith
    have y : j%2+(d-j%2-j/2)+j/2=d := by omega
    have b := wide_le (show 2 ≤ d+2 by omega) hq
    obtain ⟨S,u,r⟩ := mixed (j:=j%2) (a:=d-j%2-j/2) (b:=j/2)
      (by nlinarith) (by rw [y];exact even) (by omega) h (by omega) (by omega)
    rw [y] at u r
    have t : Even S.card := by
      rw [Nat.even_iff] at even ⊢
      rw [Nat.odd_iff] at h
      omega
    refine ⟨oddSecants S,by omega,?_⟩
    rw [inverse h t]
    unfold fallback
    omega
  | succ k =>
    have e : fallback (k+1) j=bandDeletes k j := by unfold fallback bandDeletes;omega
    rw [e]
    exact band_upper (d:=d) (k:=k) (j:=j) (by nlinarith) (by nlinarith)
      (by nlinarith) hq h even

end Larger.Inverse

end OddSecants
