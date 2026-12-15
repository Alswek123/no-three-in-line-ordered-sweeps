import LargePad

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

def target (a q : ℕ) := (a+1)*(q+1) - a*(a+3)

theorem target_eq {a q : ℕ} (h : RangeQ a q) :
    target a q + a*(a+3) = (a+1)*(q+1) := by
  apply Nat.sub_add_cancel
  unfold RangeQ at h
  have hc : a+3 ≤ q+1 := by omega
  exact Nat.mul_le_mul (Nat.le_succ _) hc

theorem padded_budget {a q k : ℕ} (h : RangeQ a q) (hk : k+1 = a) :
    target a q + (q+1+a)*k = 2*a*(q-1) := by
  have he := target_eq h
  unfold RangeQ at h
  have e : q-1+1=q := by omega
  nlinarith

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

theorem nearly_conic {a : ℕ} (ha : 1 ≤ a) (hq : RangeQ a (Fintype.card F))
    (ho : Odd (Fintype.card F)) (v : ι → F × F) (hv : Function.Injective v)
    (hm : Fintype.card ι = Fintype.card F+1+a)
    (hs : (affOdd v).card ≤ target a (Fintype.card F)) :
    (∀ l : AffLine F, (affThrough v l).card ≤ 4*a+2) ∧
    ∃ S : Finset ι, Fintype.card ι ≤ S.card + (18*a+3) ∧
      ∃ w : F × F, ∃ A B C D E : F, (D ≠ 0 ∨ E ≠ 0) ∧
      ∀ i ∈ S, quad A B C D E ((v i).1-w.1) ((v i).2-w.2) = 0 := by
  let s := extendedShift F
  have ht : (2:AlgebraicClosure (RatFunc F)) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using s.f.injective.ne (odd_char ho)
  obtain ⟨B,P,hb,free,lines,hA⟩ := make_pad s v hv ha hm
  have hj := P.cost_le.trans (lift_count s v lines hA)
  rw [hm] at hj
  have hcost := hj.trans ((Nat.add_le_add_right hs _).trans (padded_budget hq hb).le)
  obtain ⟨Q⟩ := pair_exists ha hq hm free hb hcost
  refine ⟨?_,centered ht s v hq hm Q lines⟩
  intro l
  rw [← match_code s v lines]
  exact Q.concurrency _

end Larger

end OddSecants
