import Conic
import FiniteRate
import Mathlib.Data.Nat.Prime.Infinite

/-! Relating integer determinants to the original four line families. -/

namespace Prellberg
open Conic
noncomputable section

open scoped Classical in
def Dmono (n : ℕ) (e : ℤ) :=
  (cells n e).powerset.sup (fun S => if _ : noThree S then S.card else 0)

lemma counted {n : ℕ} {e : ℤ} {S : Finset Point} (sub : S ⊆ cells n e) (legal : noThree S) :
    S.card ≤ Dmono n e := by
  classical
  unfold Dmono
  have h := Finset.le_sup (s:=(cells n e).powerset)
    (f:=fun T => if _ : noThree T then T.card else 0) (Finset.mem_powerset.mpr sub)
  simpa [legal] using h

lemma intercept {S : Finset Point} (legal : noThree S) (u : Point → ℤ)
    (along : ∀ a b c : Point, u a = u b → u a = u c → det a b c = 0) (l : ℤ) :
    ((S.filter fun p => u p = l).card : ℝ) ≤ 2 := by
  let T := S.filter fun p => u p = l
  suffices T.card ≤ 2 by exact_mod_cast this
  by_contra! h
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
  have big : 1 < (T.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b,hb,c,hc,bc⟩ := Finset.one_lt_card.mp big
  obtain ⟨ba,hb⟩ := Finset.mem_erase.mp hb
  obtain ⟨ca,hc⟩ := Finset.mem_erase.mp hc
  obtain ⟨aS,au⟩ := Finset.mem_filter.mp ha
  obtain ⟨bS,bu⟩ := Finset.mem_filter.mp hb
  obtain ⟨cS,cu⟩ := Finset.mem_filter.mp hc
  exact legal a aS b bS c cS ba.symm ca.symm bc (along a b c (au.trans bu.symm) (au.trans cu.symm))

lemma indicator_feasible {n : ℕ} {e : ℤ} {S : Finset Point} (sub : S ⊆ cells n e)
    (legal : noThree S) : feasible n e (fun p => if p ∈ S then 1 else 0) ∧
      (∑ p ∈ cells n e, if p ∈ S then (1:ℝ) else 0) = S.card := by
  let w := fun p => if p ∈ S then (1:ℝ) else 0
  have rest (g : Point → ℝ) : (∑ p ∈ cells n e, g p * w p) = ∑ p ∈ S, g p := by
    rw [← Finset.sum_subset sub (by intro x _ hx; simp [w,hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [w,hx]
  have lines (u : Point → ℤ)
      (h : ∀ a b c : Point, u a = u b → u a = u c → det a b c = 0) (l : ℤ) :
      (∑ p ∈ cells n e, if u p = l then w p else 0) ≤ 2 := by
    have r := rest (fun x => if u x = l then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at r
    rw [r, ← Finset.sum_filter]
    simpa using intercept legal u h l
  change feasible n e w ∧ (∑ p ∈ cells n e, w p) = S.card
  refine ⟨⟨fun p _ => by unfold w; split <;> norm_num,lines Prod.fst ?_,lines Prod.snd ?_,
    lines (fun a => a.1+a.2) ?_,lines (fun a => a.1-a.2) ?_⟩,?_⟩
  · intro a b c x y
    simp [det,←x,←y]
  · intro a b c x y
    simp [det,←x,←y]
  · intro a b c x y
    unfold det
    linear_combination (c.1-a.1)*x - (b.1-a.1)*y
  · intro a b c x y
    unfold det
    linear_combination -(c.1-a.1)*x + (b.1-a.1)*y
  · simpa using rest (fun _ => 1)

lemma integer_feasible {n : ℕ} {e : ℤ} {S : Finset Point} (sub : S ⊆ cells n e)
    (legal : noThree S) : (S.card:ℝ) ∈ attainable n e :=
  ⟨_,indicator_feasible sub legal⟩

theorem integer_bound (n : ℕ) (e : ℤ) (he : e=0 ∨ e=1) :
    (Dmono n e:ℝ) ≤ Lmono n e := by
  classical
  have greatest : IsGreatest (attainable n e) (Lmono n e) := by
    rw [values_eq n he,lp_eq n he]
    exact Board.Grid.maximum n e
  have pos : 0 ≤ Lmono n e := by
    have leg : noThree ∅ := by simp [noThree]
    simpa using greatest.2 (integer_feasible (Finset.empty_subset _) leg)
  refine le_trans ?_ (Nat.floor_le pos)
  rw [Nat.cast_le]
  unfold Dmono
  apply Finset.sup_le
  intro S h
  split
  · rename_i leg
    exact Nat.le_floor <| greatest.2 <| integer_feasible (Finset.mem_powerset.mp h) leg
  · exact Nat.zero_le _

theorem integer_upper :
    ∃ z : ℝ, middleRoot z ∧ ∀ n : ℕ, 1 ≤ n → ∀ e : ℤ, (e=0 ∨ e=1) →
      (Dmono n e:ℝ) ≤ (n:ℝ)*z + 17/(10*n) := by
  obtain ⟨z,hz,h⟩ := refined_upper
  exact ⟨z,hz,fun n hn e he => (integer_bound n e he).trans (h n hn e he)⟩

theorem infinitely_many_boards (m : ℕ) :
    ∃ n : ℕ, m ≤ n ∧ ∀ e : ℤ, (e=0 ∨ e=1) → n-2 ≤ Dmono n e := by
  obtain ⟨p,lo,prime⟩ := Nat.exists_infinite_primes (m+3)
  letI : Fact p.Prime := ⟨prime⟩
  have odd : p % 2 = 1 := by
    obtain ⟨k,hk⟩ := prime.odd_of_ne_two (by omega)
    omega
  refine ⟨2*p,by omega,fun e he => ?_⟩
  obtain ⟨S,hS,c,leg⟩ := monochrome p odd e he
  have := counted hS leg
  omega

#print axioms Prellberg.integer_upper
#print axioms Prellberg.infinitely_many_boards

end
end Prellberg
