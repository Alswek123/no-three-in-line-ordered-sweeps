import BandLimit
import StepExtremal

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
variable {d j k u v w n y h : ℕ}

/-- Low line loss forces a carrier containing all but fewer than h points. -/
theorem dense_line (R : Finset (PG F)) (hh : 1 ≤ h) (hd : (2*h+1)^2+1 ≤ R.card)
    (hlim : 2*j+3*h^2+1 < 2*h*R.card) (cost : pairedTotal R ≤ R.card+2*j) :
    ∃ l : PG F, (R \ linePoints l).card < h := by
  obtain ⟨l,_,high⟩ := exists_max_image univ (multiplicity R) univ_nonempty
  have mx := paired_max R (fun x => high x (mem_univ x))
  obtain ⟨v,cover,c,b⟩ := paired_split R l
  have r := force_carrier hh hd hlim cost cover mx c b
  rw [as_inter] at cover
  have u := card_sdiff_add_card_inter R (linePoints l)
  exact ⟨l,by omega⟩

theorem band_bound (R : Finset (PG F)) (ht : (2:F) ≠ 0) (hh : 1 ≤ h)
    (hd : (2*h+1)^2+1 ≤ R.card) (hlim : 2*j+3*h^2+1 < 2*h*R.card)
    (e : (oddSecants (conic F ∆ R)).card+2*j=Fintype.card F+1+R.card*Fintype.card F) :
    (conic F ∩ R).card ≤ h+1 := by
  have c := paired_defect ht R e
  obtain ⟨l,s⟩ := dense_line R hh hd hlim (by omega)
  have g := card_sdiff_add_card_inter (conic F ∩ R) (linePoints l)
  have i : ((conic F ∩ R) ∩ linePoints l).card ≤ 2 := by
    rw [← as_inter]
    exact (mult_mono l inter_subset_left).trans (arc_conic ht l)
  have a : ((conic F ∩ R) \ linePoints l).card ≤ (R \ linePoints l).card :=
    card_le_card (by
      intro x hx
      obtain ⟨q,z⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp q).2,z⟩)
  omega

/-- Number of deletions in an extremal set in the kth interval. -/
def bandDeletes (k j : ℕ) := k+1+(j+k+1)%2

theorem band_lower (hd : (2*(k+1)+1)^2+1 ≤ d)
    (hlim : 2*j+3*(k+1)^2+1 < 2*(k+1)*d)
    (hq : Wide (d+2) (Fintype.card F)) (h : Odd (Fintype.card F)) (even : Even d)
    (S : Finset (PG F)) (he : Even S.card)
    (size : S.card+2*j=Fintype.card F+1+d*Fintype.card F) :
    Fintype.card F+1+d ≤ (oddSecants S).card+2*bandDeletes k j := by
  have hd' : 2 ≤ d := by nlinarith
  have b : 2*j ≤ Fintype.card F := by
    unfold Wide at hq
    nlinarith [Nat.mul_le_mul_right d (show k+1 ≤ d by nlinarith)]
  by_contra! bad
  obtain ⟨R,t,m,z⟩ := decode hd' (le_refl _) hq h even S he (by omega)
    (by omega) (by rw [add_mul,one_mul,mul_add,mul_one];omega)
  have e : (oddSecants (conic F ∆ R)).card+2*j=Fintype.card F+1+R.card*Fintype.card F := by
    rw [t,z,size]
  have u := band_bound R (odd_char h) (Nat.succ_pos k) (by rw [t];exact hd)
    (by rw [t];exact hlim) e
  have a := delta_size (conic F) R
  rw [conic_size,t,m] at a
  have i := delta_mod h R (by rw [t];exact even)
  unfold bandDeletes at bad
  omega

end Larger.Inverse

end OddSecants
