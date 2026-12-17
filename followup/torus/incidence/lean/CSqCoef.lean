import CSqBase
/-! Prime-power coefficients and their two telescoping sums. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

def stepWt (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => (p:ℝ)^(j+1) - (p:ℝ)^j

def wt (p a j : ℕ) : ℝ := if j=a then (p:ℝ)^j else stepWt p j

lemma step_sum (p a : ℕ) : ∑ j ∈ range (a+1), stepWt p j = (p:ℝ)^a := by
  induction a with
  | zero => simp [stepWt]
  | succ a ih => rw [sum_range_succ,ih,stepWt];ring

lemma step_squares (hp : p.Prime) (a : ℕ) :
    (∑ j ∈ range (a+1), stepWt p j / ((p:ℝ)^j)^2) =
      1+(p:ℝ)⁻¹-1/(p:ℝ)^(a+1) := by
  induction a with
  | zero => simp [stepWt]
  | succ a ih =>
    rw [sum_range_succ,ih,stepWt,pow_succ _ (a+1),pow_succ _ a]
    have ne : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
    ring

lemma wt_prefix (p a : ℕ) {b : ℕ} (hb : b ≤ a) (j : ℕ) (hj : j ∈ range b) :
    wt p a j = stepWt p j := if_neg (ne_of_lt (lt_of_lt_of_le (mem_range.mp hj) hb))

lemma wt_all (p a : ℕ) (ha : 0 < a) :
    (∑ j ∈ range (a+1), wt p a j) = (p:ℝ)^a+(p:ℝ)^(a-1) := by
  rw [sum_range_succ, sum_congr rfl (wt_prefix p a le_rfl)]
  cases a with
  | zero => omega
  | succ a => rw [step_sum,wt,if_pos rfl,Nat.add_sub_cancel,add_comm]

lemma wt_squares (hp : p.Prime) (ha : 0 < a) :
    ((p^a+p^(a-1) : ℕ):ℝ) =
      ((p^a : ℕ):ℝ) * ∑ j ∈ range (a+1), wt p a j / ((p^j:ℕ):ℝ)^2 := by
  cases a with
  | zero => omega
  | succ a =>
    simp only [Nat.cast_add,Nat.cast_pow,Nat.add_sub_cancel]
    rw [sum_range_succ]
    rw [sum_congr rfl (fun j hj => congrArg (fun v : ℝ => v/((p:ℝ)^j)^2)
      (wt_prefix p (a+1) le_rfl j hj)),step_squares hp,wt,if_pos rfl,pow_succ]
    have ne : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
    ring

lemma wt_nonneg (hp : p.Prime) (a j : ℕ) : 0 ≤ wt p a j := by
  unfold wt
  split
  · positivity
  cases j with
  | zero => simp [stepWt]
  | succ i =>
    rw [stepWt]
    exact sub_nonneg.mpr (by exact_mod_cast Nat.pow_le_pow_right hp.pos (Nat.le_succ i))

lemma wt_le (p a j : ℕ) : wt p a j ≤ ((p^j:ℕ):ℝ) := by
  rw [Nat.cast_pow,wt]
  split
  · exact le_rfl
  cases j with
  | zero => simp [stepWt]
  | succ i => rw [stepWt]; exact sub_le_self _ (by positivity)

lemma agree_down (h : Agree (p^j) P Q) (hi : i ≤ j) :
    Agree (p^i) P Q := by
  simp only [Agree,Nat.cast_pow] at h ⊢
  exact ⟨dvd_trans (z_dvd _ hi) h.1,dvd_trans (z_dvd _ hi) h.2⟩

lemma agree_max (h : ¬ Agree (p^a) P Q) :
    ∃ j < a, Agree (p^j) P Q ∧ ¬ Agree (p^(j+1)) P Q := by
  let F (i : ℕ) := Agree (p^i) P Q
  let i := Nat.findGreatest F a
  have hi : i ≤ a := Nat.findGreatest_le _
  have he : F i := Nat.findGreatest_spec (Nat.zero_le a) (by simp [F,Agree])
  have ne : i ≠ a := by
    intro e
    rw [e] at he
    exact h he
  have lt := lt_of_le_of_ne hi ne
  exact ⟨i,lt,he,Nat.findGreatest_is_greatest (Nat.lt_succ_self i) lt⟩

lemma wt_part (hj : j < a) (hy : ¬ Agree (p^(j+1)) P Q)
    (hp : p.Prime) :
    (∑ i ∈ range (a+1), if Agree (p^i) P Q then wt p a i else 0) ≤ (p:ℝ)^j := by
  have sub : range (j+1) ⊆ range (a+1) := range_mono (by omega)
  rw [← sum_subset sub (by
    intro i _ h
    exact if_neg fun e => hy (agree_down e (le_of_not_gt (mt mem_range.mpr h))))]
  rw [← step_sum]
  apply sum_le_sum
  intro i hi
  rw [← wt_prefix p a hj i hi]
  split
  · exact le_rfl
  exact wt_nonneg hp _ _

end
end TorusCount
