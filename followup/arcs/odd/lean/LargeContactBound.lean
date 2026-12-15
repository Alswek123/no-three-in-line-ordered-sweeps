import LargeBranch

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

theorem contact_arith {n b r m : ℕ} (hn : 2 ≤ n) (he : r = 2*n)
    (hb : b ≤ r*(r-1)) (h : m*(n*(n-1)) ≤ b*(b-1)) :
    m ≤ 4*r^2+2 := by
  have b1 : b-1 ≤ r*(r-1)-1 := by omega
  have h1 := h.trans (Nat.mul_le_mul hb b1)
  have hr : r*(r-1) ≥ 1 := Nat.mul_pos (by omega) (by omega)
  have gap : r*(r-1)*(r*(r-1)-1) ≤ (4*r^2+2)*(n*(n-1)) := by
    zify [show 1 ≤ r by omega,show 1 ≤ n by omega,hr] at he hn ⊢
    rw [he]
    nlinarith
  exact Nat.le_of_mul_le_mul_right (h1.trans gap) (Nat.mul_pos (by omega) (by omega))

/-- In any odd characteristic, at most 4r²+2 different graph lines have
r/2 ordinary contacts at finite points. The equation need not be irreducible. -/
theorem contact_bound {K : Type*} [Field K] [IsAlgClosed K] (h2 : (2:K) ≠ 0)
    {p : Bi K} {n : ℕ} (he : td p = 2*n) (hn : 2 ≤ n)
    (s : Finset (K × K)) (h : ∀ w ∈ s, Contacts p w n) :
    s.card ≤ 4*(td p)^2+2 := by
  have hp : p ≠ 0 := by rintro rfl;rw [td_zero] at he;omega
  obtain ⟨B,hb,ha,hd⟩ := dual_exists hp
  rcases s.eq_empty_or_nonempty with e|⟨w,hw⟩
  · rw [e,card_empty]; omega
  have ht := fun w hw => (h w hw).thick h2 ha
  have hu := no_unit (ht w hw) (by omega)
  have t := polar_bound hb hu s (fun _ => n) ht
  apply contact_arith hn he hd
  simpa using t

end Larger

end OddSecants
