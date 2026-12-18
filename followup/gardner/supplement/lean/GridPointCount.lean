import GridScale
import Mathlib.Data.Nat.Choose.Factorization
import GridHeight

/-! ## Pool -/

namespace Fifths.Pool
open Finset Real
noncomputable section

/-- The prime factors of a single central binomial coefficient already suffice. -/
lemma count_primes {n : ℕ} (h : 4 ≤ n) :
    (n:ℝ)/2 ≤ (n.centralBinom.primeFactors.card : ℝ) * log (2*(n:ℝ)) := by
  have hn : 0 < n := by omega
  have hn' : (0:ℝ) < n := by positivity
  have e : log (n:ℝ) ≤ n / 2 := by
    have b := log_le_sub_one_of_pos (show (0:ℝ)<n/2 by positivity)
    rw [log_div hn'.ne' (by norm_num)] at b
    linarith only [b,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have o : 1 ≤ log 4 := by
    rw [show (4:ℝ)=2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have a : (4:ℝ)^n ≤ n * (n.centralBinom:ℝ) := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n h).le
  have b := log_le_log (by positivity) a
  have pos : (0:ℝ) < n.centralBinom := by exact_mod_cast Nat.centralBinom_pos n
  rw [log_pow,log_mul hn'.ne' pos.ne'] at b
  have upper : n.centralBinom ≤ (2*n)^n.centralBinom.primeFactors.card := by
    calc
      _ = ∏ p ∈ n.centralBinom.primeFactors, p^n.centralBinom.factorization p :=
        (Nat.factorization_prod_pow_eq_self (Nat.centralBinom_ne_zero n)).symm
      _ ≤ ∏ _p ∈ n.centralBinom.primeFactors, 2*n := by
        refine prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => ?_
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact Nat.pow_factorization_choose_le (by omega)
      _ = _ := prod_const _
  have u := log_le_log pos (Nat.cast_le.mpr upper)
  rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,log_pow] at u
  linarith only [mul_le_mul_of_nonneg_left o hn'.le,u,e,b]

variable {R h C : ℕ}

lemma large_pool (r : 2 ≤ R) (l : log R ≤ h) (t : 12 * (C+2) ≤ h) :
    ∃ P : Finset ℕ, C * R^2 ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ R^2 < p ∧ p ≤ 2*(R^2*h^2) := by
  have u : 2 ≤ h := by omega
  let n := R^2*h^2
  have b : 4 ≤ n := by
    unfold n
    exact Nat.le_trans (show 4 ≤ R^2 from Nat.pow_le_pow_left r 2)
      (Nat.le_mul_of_pos_right _ (by positivity))
  have g : log (2*(n:ℝ)) ≤ 6*h := by
    unfold n
    push_cast
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow]
    push_cast
    linarith only [l,log_le_sub_one_of_pos (by positivity : (0:ℝ)<h),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Nat.cast_nonneg (α:=ℝ) h]
  let S := n.centralBinom.primeFactors
  have e : (C+2)*R^2 ≤ S.card := by
    have w : (n:ℝ)/2 ≤ S.card * (6*(h:ℝ)) :=
      (count_primes b).trans (mul_le_mul_of_nonneg_left g (Nat.cast_nonneg _))
    have v : (12:ℝ)*(C+2) ≤ h := by exact_mod_cast t
    have d : ((C:ℝ)+2)*R^2 ≤ (S.card:ℝ) := by
      apply le_of_mul_le_mul_right _ (show (0:ℝ)<6*h by positivity)
      change ((↑(R^2*h^2:ℕ):ℝ))/2 ≤ _ at w
      push_cast at w
      linarith only [w,mul_le_mul_of_nonneg_right v (show 0 ≤ (R:ℝ)^2*h by positivity)]
    exact_mod_cast d
  refine ⟨S \ range (R^2+1),?_,?_⟩
  · have s := le_card_sdiff (range (R^2+1)) S
    rw [card_range] at s
    rw [add_mul] at e
    have := Nat.pow_le_pow_left r 2
    omega
  intro p hp
  obtain ⟨a,j⟩ := mem_sdiff.mp hp
  exact ⟨(Nat.mem_primeFactors.mp a).1,by simpa using j,
    Nat.le_two_mul_of_factorization_centralBinom_pos
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp a))⟩

end
end Fifths.Pool

/-! ## Average -/

namespace Fifths.Pool
open Finset
noncomputable section

variable {R n c : ℕ} {P : Finset ℕ}

lemma bad_bound (r : 2 ≤ R) (t : ∀ p ∈ P, p.Prime ∧ R^2 < p)
    (pos : 0 < n) (sz : n ≤ (R^10)^c) :
    (P.filter fun p => p ∣ n).card ≤ 5*c := by
  let Q := P.filter fun p => p ∣ n
  have v : Q ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(t _ a).1,b,pos.ne'⟩
  have e : (R^2)^Q.card ≤ (R^2)^(5*c) := by
    calc
      _ = ∏ _ ∈ Q, R^2 := (prod_const ..).symm
      _ ≤ ∏ p ∈ Q, p := prod_le_prod' (fun p hp => (t p (mem_filter.mp hp).1).2.le)
      _ ≤ n := Nat.le_of_dvd pos ((prod_dvd_prod_of_subset _ _ (fun p => p) v).trans (Nat.prod_primeFactors_dvd n))
      _ ≤ _ := sz.trans_eq (by rw [← pow_mul,← pow_mul,← mul_assoc]; rfl)
  exact le_of_not_gt fun k =>
    (not_lt_of_ge e) (Nat.pow_lt_pow_right (lt_of_lt_of_le (by decide : 1 < 2^2)
      (Nat.pow_le_pow_left r _)) k)

lemma average {S : Finset Site} (f : Site → ℕ) (r : 2 ≤ R)
    (t : ∀ p ∈ P, p.Prime ∧ R^2 < p) (k : 2*(5*c+1) ≤ P.card)
    (pos : ∀ x ∈ S, 0 < f x) (sz : ∀ x ∈ S, f x ≤ (R^10)^c)
    {W : ℕ} (h : ∀ p ∈ P, (S.filter fun x => ¬ p ∣ f x).card ≤ W) :
    S.card ≤ 2*W := by
  have y (x) (hx : x ∈ S) : P.card ≤ 2*(P.filter fun p => ¬p ∣ f x).card := by
    have a := bad_bound r t (pos x hx) (sz x hx)
    have b := filter_card_add_filter_neg_card_eq_card (s:=P) (fun p => p ∣ f x)
    omega
  have e : ∑ x ∈ S, (P.filter fun p => ¬p ∣ f x).card =
      ∑ p ∈ P, (S.filter fun x => ¬p ∣ f x).card := by
    have f1 (x : Site) : (P.filter fun p => ¬p ∣ f x).card =
        ∑ p ∈ P, if ¬p ∣ f x then 1 else 0 := by rw [← sum_filter]; simp
    have f2 (p : ℕ) : (S.filter fun x => ¬p ∣ f x).card =
        ∑ x ∈ S, if ¬p ∣ f x then 1 else 0 := by rw [← sum_filter]; simp
    simp_rw [f1,f2]
    rw [sum_comm]
  have a := sum_le_sum y
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,e] at a
  have b := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at b
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P.card by omega)
  linarith only [a,b]

end
end Fifths.Pool

/-! ## General -/

namespace Fifths.Jet
open Finset Real Small MvPolynomial
noncomputable section

lemma gap {N R p B : ℕ} (r : 2 ≤ R) (s : N ≤ R^B) (b : R^2 < p)
    (f : (Curve.width (2*B)).factorial ≤ R) (bp : 10 ≤ B) :
    (Curve.width (2*B)).factorial * (N^(2*B))^(Curve.width (2*B)) <
      p^((Curve.width (2*B)).choose 2) := by
  let k := Curve.width (2*B)
  have w : k*2 = (2*B+1)*(2*B+2) := width_formula _
  have g : B*(2*B)+3 ≤ k := by nlinarith
  have y : 1+B*(2*B)*k < 2*k.choose 2 := by
    rw [Nat.choose_two_right]
    have v : B*(2*B)+2 ≤ k-1 := by omega
    have t : B*(2*B)*k + 2*k ≤ k*(k-1) := by
      linarith only [Nat.mul_le_mul_left k v]
    omega
  calc
    _ ≤ R * ((R^B)^(2*B))^k :=
      Nat.mul_le_mul f (Nat.pow_le_pow_left (Nat.pow_le_pow_left s _) _)
    _ = R^(1+B*(2*B)*k) := by rw [pow_add,pow_one,pow_mul R (B*(2*B)),pow_mul R B (2*B)]
    _ < R^(2*k.choose 2) := Nat.pow_lt_pow_right r y
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left b.le _

def constant (B : ℕ) := 10 * (B * obstructionCost (2*B)) + 2

variable {N R d h B : ℕ} {a : Axis ℤ} {S : Finset Site}

lemma model_count (bp : 10 ≤ B) (n : 2 ≤ N) (r : 2 ≤ R) (s : N ≤ R^B) (w : S ⊆ board N)
    (l : Curve.width (2*B) ≤ N) (f : (Curve.width (2*B)).factorial ≤ R)
    (v : log R ≤ h) (t : 12*(constant B+2) ≤ h)
    (u : d ≤ R^2) (m : Model S N d (2*B) a) :
    (S \ bad S a (2*B)).card ≤ 2 * (2*(R^2*h^2)*(4*d)*Curve.width (2*B)) := by
  let X := S \ bad S a (2*B)
  let M := fun x : Site => (eval x (checkPoly a (2*B))).natAbs
  obtain ⟨P,k,b⟩ := Pool.large_pool r v t
  have e : 2*(5*((B*obstructionCost (2*B))*d)+1) ≤ P.card := by
    apply le_trans _ k
    unfold constant
    linarith only [Nat.mul_le_mul_left (B*obstructionCost (2*B)) u,Nat.pow_le_pow_left r 2]
  have pos (x) (hx : x ∈ X) : 0 < M x :=
    Int.natAbs_pos.mpr fun q => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,q⟩)
  have sz (x) (hx : x ∈ X) : M x ≤ (R^10)^((B*obstructionCost (2*B))*d) := by
    rw [mul_assoc B,pow_mul (R^10)]
    exact (m.small x (mem_sdiff.mp hx).1).trans (Nat.pow_le_pow_left (s.trans
      (Nat.pow_le_pow_left (Nat.le_self_pow (by decide) _) _)) _)
  refine Pool.average M r (fun p hp => ⟨(b p hp).1,(b p hp).2.1⟩) e pos sz ?_
  intro p hp
  obtain ⟨q,i,j⟩ := b p hp
  let Y := X.filter fun x => ¬p ∣ M x
  have y : Y ⊆ S := (filter_subset ..).trans sdiff_subset
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right (4*d) j))
  apply per_prime q m.diff n l (gap r s i f bp) _ m.deg
  · exact fun x hx => m.zero x (y hx)
  · exact fun x hx z => (mem_filter.mp hx).2 (Int.natCast_dvd.mp z)
  exact fun x hx => in_box w (y hx)

end
end Fifths.Jet

/-! ## Wide -/

namespace Fifths.Jet
open MvPolynomial Finset Real
noncomputable section

def pointThreshold (B : ℕ) := 12*(constant B+2) + except (2*B) + 16*Curve.width (2*B)

variable {N R h B : ℕ}

/-- A point bound at exactly the scale required by the first interpolation step. -/
theorem point_count (bp : 10 ≤ B) (n : 2 ≤ N) (r : 2 ≤ R) (s : N ≤ R^B)
    (l : Curve.width (2*B) ≤ N) (f : (Curve.width (2*B)).factorial ≤ R)
    (v : log R ≤ h) (t : pointThreshold B ≤ h) :
    PointCount N R (h^3*R^2) (2*B) := by
  intro Q q p b
  let S := traceOn (board N) Q
  let d := Q.totalDegree
  have a : S ⊆ board N := filter_subset ..
  have z : ∀ x ∈ S, eval (Curve.rat x) Q = 0 := fun x hx => (mem_filter.mp hx).2
  have j : S.card ≤ except (2*B) * d^2 + 2 * (2*(R^2*h^2)*(4*d)*Curve.width (2*B)) := by
    by_cases big : except (2*B)*d^2 < S.card
    · obtain ⟨A,m⟩ := model_exists (by omega) n a p q rfl z big
      have k := model_count bp n r s a l f v (le_trans (by unfold pointThreshold; omega) t) b.le m
      have e := card_sdiff_add_card_eq_card (show bad S A (2*B) ⊆ S from filter_subset ..)
      exact e.symm.le.trans ((Nat.add_le_add k m.exception).trans_eq (add_comm ..))
    · exact (le_of_not_gt big).trans (Nat.le_add_right ..)
  have gt : except (2*B) + 16 * Curve.width (2*B) ≤ h := by unfold pointThreshold at t; omega
  have ht : 1 ≤ h^2 := Nat.one_le_pow _ _ (by unfold pointThreshold at t; omega)
  have ds : d^2 ≤ d*R^2 := by rw [sq]; exact Nat.mul_le_mul_left _ b.le
  apply j.trans
  calc
    _ ≤ except (2*B) * (d*R^2*h^2) + 2 * (2*(R^2*h^2)*(4*d)*Curve.width (2*B)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (ds.trans (Nat.le_mul_of_pos_right _ ht))) le_rfl
    _ = (except (2*B) + 16 * Curve.width (2*B)) * (d*R^2*h^2) := by ring
    _ ≤ h * (d*R^2*h^2) := Nat.mul_le_mul_right _ gt
    _ = _ := by unfold d; ring

end
end Fifths.Jet
