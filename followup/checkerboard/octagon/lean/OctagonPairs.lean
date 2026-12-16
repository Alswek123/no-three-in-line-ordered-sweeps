import OctagonQuadratic

namespace CheckSquare
open Board Board.Grid Prellberg Prellberg.Conic
noncomputable section
variable {n m b k : ℕ} {e : ℤ} {u : Profile} {r : Root} {S : Finset Point}

def debit (m b : ℕ) (z : ℤ) : ℝ := ∑ j ∈ Finset.range b, cut (m-(j+1)) z

def discount (n : ℕ) (e : ℤ) (m b : ℕ) (i : Fin 4) (k : ℤ) : ℝ :=
  if i.val < 2 then 0 else debit m b (2*k+lineShift n e i)

def reduced (u : Profile) (n : ℕ) (e : ℤ) (m b : ℕ) (i : Fin 4) (k : ℤ) : ℝ :=
  original u n e i k - intensity n b * discount n e m b i k

theorem debit_eq (m b : ℕ) {z : ℤ} (h : (m:ℤ) ≤ |z|) :
    debit m b z = 0 := by
  exact Finset.sum_eq_zero (fun j _ =>
    if_neg (show ¬ |z| < ((m-(j+1):ℕ):ℤ) by omega))

theorem correction_eq (m b : ℕ) {z : ℤ} (h : |z| < (m:ℤ)) :
    correction m b z = -debit m b z := by
  unfold correction debit
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have a : |z| < ((m+j+1:ℕ):ℤ) := by omega
  simp only [cut,if_pos a,if_pos h,sub_self,zero_sub]

theorem reduced_nn (hu : u.Exact r) (h : Band r n m b) (e : ℤ) :
    ∀ i k, 0 ≤ reduced u n e m b i k := by
  intro i k
  have s := adjusted_nn hu h e i k
  unfold adjusted bill at s
  unfold reduced discount
  by_cases g : i.val < 2
  · simpa only [if_pos g,mul_zero,sub_zero] using original_nn u n e i k
  rw [if_neg g] at s ⊢
  rcases lt_or_ge |2*k+lineShift n e i| (m:ℤ) with l|l
  · rwa [correction_eq m b l,mul_neg,←sub_eq_add_neg] at s
  rw [debit_eq m b l,mul_zero,sub_zero]
  exact original_nn _ _ _ _ _

def shortfall (m b : ℕ) (z : ℤ) :=
  ∑ j ∈ Finset.range b, (1-cut (m+j+1) z-cut (m-(j+1)) z)

theorem reduced_line (h : Band r n m b) (z : ℤ) :
    intensity n b * shortfall m b z ≤
      1.46 * max 0 (|(z:ℝ)|/n-alpha r/2) - intensity n b * debit m b z := by
  rcases lt_or_ge |z| (m:ℤ) with l|l
  · have p : shortfall m b z = -debit m b z := by
      unfold shortfall debit
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have a : |z| < ((m+j+1:ℕ):ℤ) := by omega
      simp only [cut,if_pos a,sub_self,zero_sub]
    rw [p,mul_neg]
    linarith only [le_max_left (0:ℝ) (|(z:ℝ)|/n-alpha r/2)]
  have p : shortfall m b z + correction m b z = b := by
    unfold shortfall correction
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _j ∈ Finset.range b, (1:ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have a : ¬ |z| < ((m-(j+1):ℕ):ℤ) := by omega
        simp only [cut,if_neg a,if_neg (not_lt.mpr l)]
        ring
      _ = _ := by simp
  rw [debit_eq m b l]
  have c := corrected_line h z
  rw [if_neg (not_lt.mpr l)] at c
  linarith only [c,congrArg (fun w => intensity n b*w) p]

def saving (n m b : ℕ) (q : Point) :=
  ∑ j ∈ Finset.range b,
    ((if inside n (m+j+1) q then (1:ℝ) else 0) +
      (if inside n (m-(j+1)) q then (1:ℝ) else 0))

theorem cut_pair (n m : ℕ) (q : Point) :
    cut m (q.1+q.2+1-n)+cut m (q.1-q.2) ≤
      1+(if inside n m q then (1:ℝ) else 0) := by
  unfold cut
  simp only [inside]
  by_cases a : |q.1+q.2+1-(n:ℤ)| < (m:ℤ) <;>
    by_cases c : |q.1-q.2| < (m:ℤ) <;> norm_num [a,c]

theorem compare_saving (n m b : ℕ) (q : Point) :
    -saving n m b q ≤ shortfall m b (q.1+q.2+1-n)+shortfall m b (q.1-q.2) := by
  unfold saving shortfall
  rw [← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  linarith only [cut_pair n (m+j+1) q,cut_pair n (m-(j+1)) q]

theorem reduced_site (hu : u.Exact r) (h : Band r n m b) (q : Site n e) :
    1 - intensity n b * saving n m b q.val ≤
      cost4 (reduced u n e m b) e q.val.1 q.val.2 := by
  let a := q.val.1+q.val.2+1-(n:ℤ)
  let c := q.val.1-q.val.2
  have par := (Finset.mem_filter.mp q.property).2
  have i : 2*((q.val.1+q.val.2-e)/2)+lineShift n e 2 = a := by
    simp only [lineShift,if_true]
    unfold a
    omega
  have j : 2*((q.val.1-q.val.2-e)/2)+lineShift n e 3 = c := by
    simp [lineShift,c]
    omega
  have v : cost4 (reduced u n e m b) e q.val.1 q.val.2 =
      cost4 (original u n e) e q.val.1 q.val.2 -
      intensity n b * (debit m b a+debit m b c) := by
    unfold cost4 reduced discount
    simp +decide [i,j]
    ring
  have w := siteCost hu h.pos q
  rw [tail_eq] at w
  change 1+1.46*tail (alpha r) n q.val ≤ cost4 (original u n e) e q.val.1 q.val.2 at w
  have l := reduced_line h a
  have g := reduced_line h c
  have y : tail (alpha r) n q.val =
      max 0 (|(a:ℝ)|/n-alpha r/2)+max 0 (|(c:ℝ)|/n-alpha r/2) := by simp [a,c,tail]
  rw [y] at w
  rw [v]
  have d : -saving n m b q.val ≤ shortfall m b a + shortfall m b c :=
    compare_saving n m b q.val
  linarith only [mul_le_mul_of_nonneg_left d h.nn,l,g,w]

end
end CheckSquare
