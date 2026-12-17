import CSqSlopes
import CSqCoef
import CSqPairs
/-! Charges for truncated congruence levels on a rectangular prime-power factor. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

variable {t : Pair}

def pointWt (p j : ℕ) (t : Pair) : ℝ :=
  if Agree (p^j) t.1 t.2 then (p:ℝ)^j else 0

def moreX (p j : ℕ) (t : Pair) : Prop :=
  z p (j+1) ∣ t.2.1-t.1.1 ∧ z p j ∣ t.2.2-t.1.2

def extraWt (p j : ℕ) (t : Pair) : ℝ :=
  if moreX p j t then (p:ℝ)^j else 0

def used (p j : ℕ) (t : Pair) : ℝ :=
  ∑ i ∈ range j, (pointWt p i t - extraWt p i t)

lemma extra (h : moreX p j t) : Agree (p^j) t.1 t.2 := by
  simp only [Agree,Nat.cast_pow]
  exact ⟨dvd_trans (z_dvd _ (Nat.le_succ _)) h.1,h.2⟩

lemma point_nonneg (p j : ℕ) (t : Pair) : 0 ≤ pointWt p j t := by
  unfold pointWt
  split <;> positivity

lemma skip_order (h : Agree (p^j) t.1 t.2) : used p j t = 0 := by
  apply sum_eq_zero
  intro i hi
  have hx : moreX p i t := by
    simp only [Agree,Nat.cast_pow] at h
    exact ⟨dvd_trans (z_dvd p (mem_range.mp hi)) h.1,
      dvd_trans (z_dvd p (mem_range.mp hi).le) h.2⟩
  rw [pointWt,if_pos (extra hx),extraWt,if_pos hx,sub_self]

lemma next_used (p j : ℕ) (t : Pair) :
    used p (j+1) t = if Agree (p^j) t.1 t.2 ∧ ¬ moreX p j t then (p:ℝ)^j else used p j t := by
  rw [used,sum_range_succ,← used]
  by_cases h : Agree (p^j) t.1 t.2
  · rw [skip_order h]
    by_cases g : moreX p j t <;> simp [pointWt,extraWt,h,g]
  · have g := mt extra h
    simp [pointWt,extraWt,h,g]

lemma used_le (hp : p.Prime) (k : ℕ) (hj : j ≤ a) (t : Pair) :
    used p j t ≤ (ax p a k).w t.1 t.2 := by
  induction j with
  | zero =>
    rw [used,sum_range_zero]
    exact Nat.cast_nonneg _
  | succ i ih =>
    rw [next_used]
    split
    · rename_i h
      exact ax_first hp k hj h.1 (fun h' => h.2 ⟨h',by
        have f := h.1.2
        simpa only [Nat.cast_pow] using f⟩)
    · exact ih (by omega)

lemma used_small (hp : p.Prime) (j : ℕ) (t : Pair) :
    used p j t + pointWt p j t ≤ (p:ℝ)^j := by
  by_cases h : Agree (p^j) t.1 t.2
  · rw [skip_order h,zero_add,pointWt,if_pos h]
  rw [pointWt,if_neg h,add_zero]
  clear h
  induction j with
  | zero => simp [used]
  | succ i ih =>
    have hi : (p:ℝ)^i ≤ (p:ℝ)^(i+1) := by
      exact_mod_cast Nat.pow_le_pow_right hp.pos (Nat.le_succ i)
    rw [next_used]
    split
    · exact hi
    · exact ih.trans hi

lemma used_final (hp : p.Prime) (k a : ℕ) (t : Pair) :
    used p a t + pointWt p a t ≤ (ax p a k).w t.1 t.2 := by
  by_cases h : Agree (p^a) t.1 t.2
  · rw [skip_order h,zero_add,pointWt,if_pos h,Frame.w,ax_last h,ax_size,Nat.cast_pow]
  rw [pointWt,if_neg h,add_zero]
  exact used_le hp k le_rfl t

lemma geo (hp : p.Prime) (j : ℕ) (t : Pair) :
    (∑ i ∈ range j, pointWt p i t) ≤ (p:ℝ)^j := by
  induction j with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,pow_succ]
    have hx : pointWt p i t ≤ (p:ℝ)^i := by unfold pointWt;split <;> first | rfl | positivity
    have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (p:ℝ)^i by positivity)]

lemma geo_w (hp : p.Prime) (k : ℕ) (hj : j ≤ a) (t : Pair) :
    (∑ i ∈ range j, pointWt p i t) ≤ 2*((ax p a k).w t.1 t.2 + (bx p a k).w t.1 t.2) := by
  induction j with
  | zero =>
    rw [sum_range_zero]
    unfold Frame.w
    positivity
  | succ i ih =>
    rw [sum_range_succ,pointWt]
    split
    · rename_i h
      have h1 := both_lower hp k (show i ≤ a by omega) h
      linarith only [h1,geo hp i t]
    · rw [add_zero]; exact ih (by omega)

end
end TorusCount
