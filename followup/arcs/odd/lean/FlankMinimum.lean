import FlankForce
import FlankFallback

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

def chosen (F : Type*) [Field F] [Fintype F] (d k j : ℕ) : ℕ :=
  if j%2=k%2 ∧ AxisTest F d k j then k+2 else fallback k j

theorem full_upper (hd : (2*k+3)^2 < d) (even : Even d)
    (lo : 2*d*k ≤ 2*j+3*k^2+1) (hi : 2*j+3*(k+1)^2+1 < 2*(k+1)*d)
    (h : Odd (Fintype.card F)) (hq : Wide (d+2) (Fintype.card F)) :
    ∃ S : Finset (PG F), S.card+2*j=Fintype.card F+1+d*Fintype.card F ∧
      (oddSecants S).card+2*chosen F d k j=Fintype.card F+1+d := by
  unfold chosen
  split
  next ok =>
    have u := wide_le (show 2 ≤ d+2 by omega) hq
    obtain ⟨T,t,e⟩ := test_frame hd even h (by omega) ok.1 hi ok.2
    have ht : Even T.card := by
      rw [Nat.even_iff] at even ⊢
      rw [Nat.odd_iff] at h
      omega
    exact ⟨oddSecants T,e,by rw [inverse h ht];exact t⟩
  exact fallback_set hd even lo hi h hq

theorem full_minimum (hd : (2*k+3)^2 < d) (even : Even d)
    (lo : 2*d*k ≤ 2*j+3*k^2+1) (hi : 2*j+3*(k+1)^2+1 < 2*(k+1)*d)
    (h : Odd (Fintype.card F)) (hq : Wide (d+2) (Fintype.card F)) :
    IsLeast {s : ℕ | ∃ S : Finset (PG F), S.card=(d+1)*Fintype.card F+1-2*j ∧
      (oddSecants S).card=s} (Fintype.card F+1+d-2*chosen F d k j) := by
  obtain ⟨R,r,b⟩ := full_upper hd even lo hi h hq
  rw [add_mul d 1,one_mul]
  constructor
  · exact ⟨R,by omega,by omega⟩
  rintro y ⟨S,t,rfl⟩
  have he : Even S.card := by
    have x : Even (d*Fintype.card F) := even.mul_right _
    rw [Nat.even_iff] at x ⊢
    rw [Nat.odd_iff] at h
    omega
  have eq : R.card=S.card := by omega
  have er : Even R.card := by rwa [eq]
  have m := even_mod R er
  rw [eq,← even_mod S he] at m
  have l := band_lower (by rw [show 2*(k+1)+1=2*k+3 by omega];exact hd)
    hi hq h even S he (by omega)
  unfold bandDeletes at l
  by_contra! bad
  have g : chosen F d k j+2 ≤ k+2 := by omega
  unfold chosen at g
  split at g
  · omega
  rename_i no
  unfold fallback at g
  have p : j%2=k%2 := by omega
  apply no
  refine ⟨p,band_necessary hd even hi h hq S he (by omega) ?_⟩
  have v : chosen F d k j=k := by
    rw [chosen,if_neg no,fallback];omega
  omega

end Larger.Inverse

end OddSecants
