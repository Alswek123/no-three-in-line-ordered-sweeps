import BandParams
import BandGrow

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

theorem band_upper (hd : (2*(k+1)+1)^2+1 ≤ d)
    (lo : 2*d*k < 2*j+k^2) (hi : 2*j+3*(k+2)^2+1 < 2*(k+2)*d)
    (hq : Wide (d+2) (Fintype.card F)) (h : Odd (Fintype.card F)) (even : Even d) :
    ∃ S : Finset (PG F), S.card+2*j=Fintype.card F+1+d*Fintype.card F ∧
      (oddSecants S).card+2*bandDeletes k j=Fintype.card F+1+d := by
  obtain ⟨u,c,n,e,hu,dec,hc,bd,r,t⟩ := band_params hd lo hi even
  have big : (u+k)*(u+k+4) ≤ Fintype.card F := by
    rw [dec]
    unfold Wide at hq
    nlinarith
  obtain ⟨l,R,s,sz,m,a,z⟩ := band_grow hc h r hu big
  obtain ⟨b,i⟩ := band_weight h s (sz.trans dec) m dec a z t
  have he : Even (conic F ∆ R).card := by
    rw [Nat.even_iff] at even ⊢
    rw [Nat.odd_iff] at h
    omega
  exact ⟨_,i,by rw [inverse h he,← bd];exact b⟩

theorem band_minimum (hd : (2*(k+1)+1)^2+1 ≤ d)
    (lo : 2*d*k < 2*j+k^2) (hi : 2*j+3*(k+1)^2+1 < 2*(k+1)*d)
    (hq : Wide (d+2) (Fintype.card F)) (h : Odd (Fintype.card F)) (even : Even d) :
    IsLeast {s : ℕ | ∃ S : Finset (PG F), S.card=(d+1)*Fintype.card F+1-2*j ∧
      (oddSecants S).card=s} (Fintype.card F+1+d-2*bandDeletes k j) := by
  obtain ⟨R,r,b⟩ := band_upper hd lo (by nlinarith) hq h even
  rw [add_mul d 1,one_mul]
  constructor
  · exact ⟨R,by omega,by omega⟩
  rintro y ⟨S,t,rfl⟩
  have he : Even S.card := by
    have x : Even (d*Fintype.card F) := even.mul_right _
    rw [Nat.even_iff] at x ⊢
    rw [Nat.odd_iff] at h
    omega
  have g := band_lower hd hi hq h even S he (by omega)
  omega

end Larger.Inverse

end OddSecants
