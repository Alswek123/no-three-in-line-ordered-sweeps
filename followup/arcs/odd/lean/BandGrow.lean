import BandSeed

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

theorem band_grow (hc : c ≤ 2) (h : Odd (Fintype.card F))
    (he : c+n+e=u) (hu : 2 ≤ u) (hq : (u+k)*(u+k+4) ≤ Fintype.card F) :
    ∃ (l : PG F) (R : Finset (PG F)), BandShape R l ∧ R.card=u+k ∧
      multiplicity R l=u ∧ (conic F ∩ R).card=c+k ∧
      (∑ x ∈ oddSecants (conic F), multiplicity R x)=(c+k)+2*e := by
  induction k with
  | zero => exact band_seed hc h he (by nlinarith)
  | succ k ih =>
    obtain ⟨l,R,s,sz,m,r,t⟩ := ih (by nlinarith)
    obtain ⟨p,hp,hn,z,w⟩ := s.grow (odd_char h) (by omega) (by rw [sz];nlinarith)
    refine ⟨l,insert p R,w,?_,z.trans m,?_,?_⟩
    · rw [card_insert_of_not_mem hn,sz];omega
    · have i : conic F ∩ insert p R = insert p (conic F ∩ R) := by
        ext y
        simp only [mem_inter,mem_insert]
        by_cases a : y=p
        · simp [a,hp]
        tauto
      rw [i,card_insert_of_not_mem (by simp [hn]),r,add_assoc]
    rw [flags_count,sum_insert hn,tangent_one (odd_char h) hp,← flags_count,t]
    omega

theorem band_weight (h : Odd (Fintype.card F)) (s : BandShape R l)
    (sz : R.card=d) (m : multiplicity R l=u) (hs : u+k=d)
    (r : (conic F ∩ R).card=c+k)
    (t : (∑ x ∈ oddSecants (conic F), multiplicity R x)=(c+k)+2*e)
    (fj : 2*j+k^2+u%2=2*d*k+2*c+4*e) :
    (conic F ∆ R).card+2*(c+k)=Fintype.card F+1+d ∧
    (oddSecants (conic F ∆ R)).card+2*j=Fintype.card F+1+d*Fintype.card F := by
  have b := delta_size (conic F) R
  rw [conic_size,r,sz] at b
  refine ⟨b,?_⟩
  have i := (flag_lower R (oddSecants (conic F))).2.mpr s.tangent
  rw [t] at i
  have z := delta_size (oddSecants (conic F)) (oddSecants R)
  rw [← linear,odd_conic_card (odd_char h),i] at z
  have y := s.total u m
  have g := paired_odd R
  rw [sz] at y g
  have p : paired u+u%2=u := by unfold paired;omega
  rw [← hs] at y g fj ⊢
  nlinarith only [z,y,g,p,fj]

end Larger.Inverse

end OddSecants
