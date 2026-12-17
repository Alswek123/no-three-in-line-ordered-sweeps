import InfoLoss

open Finset
noncomputable section
namespace Reveal

variable {V : Type} [Fintype V] [DecidableEq V]
variable {p : V → ℝ} {q : V → V → ℝ} {r x y : V} {B : Finset V}
variable {t u : ℝ}


def link (p : V → ℝ) (B : Finset V) (r x y : V) : ℝ :=
  if r ∈ B ∧ x ∈ B ∧ y ∈ B ∧ r ≠ x ∧ r ≠ y ∧ x ≠ y then p x * p y else 0

def danger (p : V → ℝ) (B : Finset V) (r : V) : ℝ :=
  ∑ x, ∑ y, link p B r x y

def charge (p : V → ℝ) (q : V → V → ℝ) (B : Finset V) (r x : V) : ℝ :=
  if r ∈ B ∧ x ∈ B ∧ r ≠ x then bill p q r x else 0

def supportOn (p : V → ℝ) (t : ℝ) (B : Finset V) : Finset V := B ∩ light p t

def partners (p : V → ℝ) (q : V → V → ℝ) (t : ℝ) (B : Finset V) (r : V) :=
  (supportOn p t B).filter fun x => r ≠ x ∧ p x ≤ 2 * q r x

def accessible (p : V → ℝ) (q : V → V → ℝ) (t : ℝ) (B : Finset V) (r : V) :=
  ∑ x ∈ partners p q t B r, p x

omit [Fintype V] in
theorem link_nn (hp : ∀ x, 0 ≤ p x) (B : Finset V) (r x y : V) :
    0 ≤ link p B r x y := by
  unfold link
  split
  · exact mul_nonneg (hp x) (hp y)
  · exact le_rfl

theorem danger_nn (hp : ∀ x, 0 ≤ p x) (B : Finset V) (r : V) :
    0 ≤ danger p B r := sum_nonneg fun _ _ => sum_nonneg fun _ _ => link_nn hp _ _ _ _

theorem charge_nn (h : PairLaw p q) (B : Finset V) (r x : V) :
    0 ≤ charge p q B r x := by
  unfold charge
  split
  · exact h.cost r x
  · exact le_rfl

theorem support_mem (hx : x ∈ supportOn p t B) : x ∈ B ∧ p x ≤ t := by
  simpa [supportOn,light] using hx

theorem pair_danger (h : PairLaw p q) (hr : r ∈ B)
    (hx : x ∈ partners p q t B r) (hy : y ∈ partners p q t B r) :
    p x * p y - (if x = y then p x * t else 0) ≤ 4 * link (q r) B r x y := by
  obtain ⟨xs,rx,xd⟩ := mem_filter.mp hx
  obtain ⟨ys,ry,yd⟩ := mem_filter.mp hy
  obtain ⟨xb,xt⟩ := support_mem xs
  by_cases hxy : x = y
  · subst y
    simp only [if_true]
    exact (sub_nonpos.mpr (mul_le_mul_of_nonneg_left xt (h.nonneg x))).trans
      (mul_nonneg (by norm_num) (link_nn (h.nn _) _ _ _ _))
  rw [if_neg hxy, sub_zero,link,if_pos ⟨hr,xb,(support_mem ys).1,rx,ry,hxy⟩]
  nlinarith [mul_le_mul xd yd (h.nonneg y) (mul_nonneg (by norm_num) (h.nn r x))]

theorem partner_risk (h : PairLaw p q) (t : ℝ) (hr : r ∈ B) :
    accessible p q t B r ^ 2 - accessible p q t B r * t ≤
    4 * danger (q r) B r := by
  let T := partners p q t B r
  have a := sum_le_sum (s := T) fun x hx => sum_le_sum (s := T) fun y hy =>
    pair_danger h hr hx hy
  have b : ∑ x ∈ T, ∑ y ∈ T, link (q r) B r x y ≤ danger (q r) B r := by
    refine le_trans (sum_le_sum fun x _ => ?_) (sum_le_sum_of_subset_of_nonneg
      (f := fun x => ∑ y, link (q r) B r x y) (subset_univ T) ?_)
    · exact sum_le_sum_of_subset_of_nonneg (subset_univ T) fun _ _ _ => link_nn (h.nn r) _ _ _ _
    · exact fun _ _ _ => sum_nonneg fun _ _ => link_nn (h.nn r) _ _ _ _
  have hc (x : V) (hx : x ∈ T) :
      ∑ y ∈ T, (p x * p y - (if x = y then p x * t else 0)) =
        p x * (∑ y ∈ T, p y) - p x * t := by
    rw [sum_sub_distrib,← mul_sum]
    simp [hx]
  have he := sum_congr (s₁ := T) rfl hc
  rw [he, sum_sub_distrib, ← sum_mul, ← sum_mul] at a
  simp only [← mul_sum] at a
  exact le_trans (by simpa only [accessible,T,sq] using a)
    (mul_le_mul_of_nonneg_left b (by norm_num))

def lm (p : V → ℝ) (t : ℝ) (B : Finset V) : ℝ := ∑ x ∈ supportOn p t B, p x

def toll (p : V → ℝ) (q : V → V → ℝ) (B : Finset V) (r : V) : ℝ :=
  ∑ x, charge p q B r x

theorem cost_pt (h : PairLaw p q) (hr : r ∈ supportOn p t B)
    (hx : x ∈ supportOn p t B) :
    p r * p x ≤ p r * (if r ≠ x ∧ p x ≤ 2 * q r x then p x else 0) +
      (if r = x then p r * t else 0) + 12 * charge p q B r x := by
  by_cases ne : r = x
  · subst x
    simpa [charge] using mul_le_mul_of_nonneg_left (support_mem hr).2 (h.nonneg r)
  rw [if_neg ne,add_zero]
  split
  · exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (charge_nn h _ _ _))
  next hno =>
    have hc := fee_half (h.nonneg x) (h.nn r x) (le_of_not_ge fun e => hno ⟨ne,e⟩)
    rw [charge,if_pos ⟨(support_mem hr).1,(support_mem hx).1,ne⟩,bill]
    linarith [mul_le_mul_of_nonneg_left hc (h.nonneg r)]

theorem cost_site (h : PairLaw p q) (hr : r ∈ supportOn p t B) :
    p r * lm p t B ≤ p r * accessible p q t B r + p r * t + 12 * toll p q B r := by
  have w := sum_le_sum fun x hx => cost_pt h hr hx
  have s : ∑ x ∈ supportOn p t B, charge p q B r x ≤ toll p q B r :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => charge_nn h _ _ _
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at w
  simpa only [lm,accessible,partners,sum_filter,sum_ite_eq,if_pos hr] using
    w.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left s (by norm_num : (0:ℝ) ≤ 12)))

theorem point_line (h : PairLaw p q) (hr : r ∈ supportOn p t B)
    (hu : 0 ≤ u) (ht : 0 ≤ t) (htu : 8*t ≤ u) :
    2 * u * (p r * lm p t B) - 2 * u^2 * p r ≤
      4 * (p r * danger (q r) B r) + 24 * u * toll p q B r := by
  have hc := cost_site h hr
  have hd := partner_risk h t (support_mem hr).1
  have hsmall : 2*u*t + (u+t/2)^2 ≤ 2*u^2 := by
    nlinarith [mul_le_mul_of_nonneg_right htu hu,mul_le_mul_of_nonneg_right htu ht]
  have hb : 2*u*accessible p q t B r - (u+t/2)^2 ≤ 4 * danger (q r) B r := by
    nlinarith [sq_nonneg (accessible p q t B r - (u+t/2))]
  linarith [mul_le_mul_of_nonneg_left hc (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu),
    mul_le_mul_of_nonneg_left hb (h.nonneg r),mul_le_mul_of_nonneg_left hsmall (h.nonneg r)]

theorem one_line (h : PairLaw p q) (B : Finset V) (hu : 0 ≤ u)
    (ht : 0 ≤ t) (htu : 8*t ≤ u) :
    u^2 * lm p t B - u^3 ≤
    2 * (∑ r, p r * danger (q r) B r) + 12 * u * (∑ r, toll p q B r) := by
  have s := sum_le_sum (s := supportOn p t B) fun r hr => point_line h hr hu ht htu
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum, sum_add_distrib,
    ← mul_sum, ← mul_sum] at s
  have b : ∑ r ∈ supportOn p t B, toll p q B r ≤ ∑ r, toll p q B r :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      sum_nonneg fun _ _ => charge_nn h _ _ _
  have c : ∑ r ∈ supportOn p t B, p r * danger (q r) B r ≤
      ∑ r, p r * danger (q r) B r :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ =>
      mul_nonneg (h.nonneg r) (danger_nn (h.nn r) _ _)
  change 2*u*(lm p t B * lm p t B) - 2*u^2 * lm p t B ≤ _ at s
  linarith [mul_le_mul_of_nonneg_left b hu, mul_nonneg hu (sq_nonneg (lm p t B-u))]

end Reveal
