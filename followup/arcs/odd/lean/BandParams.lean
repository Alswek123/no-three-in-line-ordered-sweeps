import BandCarrier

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

theorem square_four (k : ℕ) : (k^2+k%2)%4=(2*k)%4 := by
  have h : k=2*(k/2) ∨ k=2*(k/2)+1 := by omega
  rcases h with i|i
  · have a : k^2=4*((k/2)^2) := by
      calc
        _ = (2*(k/2))^2 := congrArg (·^2) i
        _ = _ := by ring
    omega
  have a : k^2=4*((k/2)^2+k/2)+1 := by
    calc
      _ = (2*(k/2)+1)^2 := congrArg (·^2) i
      _ = _ := by ring
  omega

theorem band_params (hd : (2*(k+1)+1)^2+1 ≤ d)
    (lo : 2*d*k < 2*j+k^2) (hi : 2*j+3*(k+2)^2+1 < 2*(k+2)*d)
    (he : Even d) :
    ∃ u c n e : ℕ, 2 ≤ u ∧ u+k=d ∧ c ≤ 2 ∧ c+k=bandDeletes k j ∧
      c+n+e=u ∧ 2*j+k^2+u%2=2*d*k+2*c+4*e := by
  let u := d-k
  let c := 1+(j+k+1)%2
  have s : k+2 ≤ d := by nlinarith
  have dec : u+k=d := by unfold u;omega
  have cu : 1 ≤ c ∧ c ≤ 2 := by unfold c;omega
  have em : (2*d*k)%4=0 := by
    obtain ⟨x,rfl⟩ := he
    rw [show 2*(x+x)*k=4*(x*k) by ring]
    omega
  rw [Nat.even_iff] at he
  have r := square_four k
  have p : (2*j+k^2+u%2)%4=(2*d*k+2*c)%4 := by unfold c;omega
  have fit : 2*j+k^2+u%2 ≤ 2*d*k+2*c+4*(u-c) := by
    have t : u%2 ≤ 1 := by omega
    have a : u-c+c=u := by omega
    nlinarith
  have i : 2*d*k+2*c ≤ 2*j+k^2+u%2 := by omega
  let e := (2*j+k^2+u%2-(2*d*k+2*c))/4
  refine ⟨u,c,u-c-e,e,by omega,dec,cu.2,?_,?_,?_⟩
  · unfold bandDeletes c;omega
  · unfold e;omega
  unfold e;omega

end Larger.Inverse

end OddSecants
