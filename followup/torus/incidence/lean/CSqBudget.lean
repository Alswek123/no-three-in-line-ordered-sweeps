import CSqAverage
import CSqWeighted
/-! The direction budget after discarding all damaged pairs, including the diagonal. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

variable {J : ℕ}

def fixedCost (p a k J : ℕ) (T : Pairs) (d : ℕ) : ℝ :=
  (1+2/(J:ℝ))*(ax p a k).score (agreeSet T d) + (2/(J:ℝ))*(bx p a k).score (agreeSet T d)

lemma cost_nonneg (p a k J : ℕ) (T : Pairs) (d : ℕ) : 0 ≤ fixedCost p a k J T d :=
  add_nonneg (mul_nonneg (by positivity) (Frame.score_zero _ _))
    (mul_nonneg (by positivity) (Frame.score_zero _ _))

lemma blended_cost (hp : p.Prime) (a k m n : ℕ) (hJ : 0 < J) (S : Board) (d : ℕ) :
    counted (blend p a J) S d ≤ fixedCost p a k J (good m n S) d +
      (p:ℝ)^(J-1) * (damage m n S).card := by
  have e : agreeSet (S ×ˢ S) d =
      agreeSet (good m n S) d ∪ agreeSet (damage m n S) d := by
    rw [← joined_pairs (m:=m) (n:=n)]
    exact filter_union _ _ _
  have hd : Disjoint (agreeSet (good m n S) d) (agreeSet (damage m n S) d) :=
    separate.mono (filter_subset _ _) (filter_subset _ _)
  rw [counted,e,sum_union hd]
  apply add_le_add
  · unfold fixedCost Frame.score
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun t _ => blend_le hp k a hJ t
  · have ht := sum_le_card_nsmul (agreeSet (damage m n S) d) (blend p a J)
      ((p:ℝ)^(J-1)) fun e _ => blend_small hp a J e
    rw [nsmul_eq_mul,mul_comm] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast card_le_card (show agreeSet (damage m n S) d ⊆ damage m n S
        from filter_subset _ _)) (by positivity))

lemma bx_cap (hp : p.Prime) (a : ℕ) (hk : 0 < k) : (bx p a k).dirs.card ≤ k*p^a := by
  cases a with
  | zero =>
    have h : units p 0 = ∅ := by
      ext x
      simp only [mem_units,box,mem_Ico,z,pow_zero,not_mem_empty,iff_false]
      rintro ⟨⟨hx,hy⟩,hn⟩
      exact hn (by rw [show x = 0 by omega]; exact dvd_zero _)
    have he : (mult p 0).card ≤ 1 := by
      simpa using card_le_card (mult_sub p 0)
    simpa [bx,pool,h] using he.trans hk
  | succ a =>
    apply (bx_size hp (Nat.succ_pos a) k).trans
    rw [Nat.succ_eq_add_one,Nat.add_sub_cancel,pow_succ',← mul_assoc]
    have hj := Nat.mul_le_mul_left k (show 1 ≤ p from hp.pos)
    rw [Nat.mul_one] at hj
    exact Nat.mul_le_mul_right _ (by rw [Nat.mul_sub,Nat.mul_one]; omega)

lemma Bundle.parts (A : Bundle h) (F : Frame m n) (hc : m.Coprime h) (hm : n ∣ m)
    (S : Board) :
    A.applyTo (fun d => F.score (agreeSet (good (m*h) (n*h) S) d)) ≤
      S.card * ((F.dirs.card:ℝ) * A.F.dirs.card) := by
  let T := good (m*h) (n*h) S
  have hw := weighted A T (fun e => F.w e.1 e.2) (fun _ => Nat.cast_nonneg _)
  have ht := (F.cross A.F hc hm).score_bound S
  change _ ≤ S.card * (((F.dirs ×ˢ A.F.dirs).card):ℝ) at ht
  rw [card_product,Nat.cast_mul] at ht
  refine hw.trans (le_trans (le_of_eq ?_) ht)
  exact sum_congr rfl fun i _ => by rw [Frame.cross_w,mul_comm]

end
end TorusCount
