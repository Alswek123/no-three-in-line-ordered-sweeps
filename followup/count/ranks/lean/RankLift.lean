import RankCharge
import RankLayers

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! Several ranks may be charged simultaneously. Thresholds for
restricting a third moment may be stricter than the charging ones. -/
variable {V : Type} [Fintype V] {p : V → ℝ} {q : V → V → ℝ}
  {n : ℕ} {w a c : ℕ → ℝ}

def lifted (n : ℕ) (w c : ℕ → ℝ) (p : V → ℝ) : ℝ :=
  stack n w (fun i => potential (c i) p)

def atom (n : ℕ) (w c : ℕ → ℝ) (p : ℝ) : ℝ :=
  stack n w (fun i => min p (c i))

theorem lift_charge (h : PairLaw p q)
    (hw : ∀ i, i < n → w (i+1) ≤ w i)
    (hc : ∀ i, i < n → 0 < c (i+1))
    (B : V → V → ℝ) (hb : ∀ x y, B x y ≤ 1)
    (hd : ∀ x y, B x y > 0 → q x y = 0) :
    (∑ x, ∑ y, p x*(B x y*atom n w c (p y))) ≤
    lifted n w c p - ∑ x, p x * lifted n w c (q x) := by
  let d := fun i => w i-w (i+1)
  have f : (∑ i ∈ range n, d i*charge (c (i+1)) p B) ≤
      ∑ i ∈ range n, d i*(potential (c (i+1)) p -
        ∑ x, p x * potential (c (i+1)) (q x)) :=
    sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (cap_drop h (hc i (mem_range.mp hi)) B hb hd)
        (sub_nonneg.mpr (hw i (mem_range.mp hi)))
  apply le_of_eq_of_le _ (le_of_le_of_eq f _)
  · unfold charge atom stack
    simp only [mul_sum]
    rw [sum_comm (s:=range n)]
    apply sum_congr rfl
    intro x _
    rw [sum_comm (s:=range n)]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro i _
    unfold d
    ring
  · unfold lifted stack
    simp only [mul_sub,mul_sum,sum_sub_distrib]
    congr 1
    rw [sum_comm (s:=range n)]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro i _
    unfold d
    ring

omit [Fintype V] in
theorem sum_atoms (s : Finset V) (p : V → ℝ) :
    ∑ x ∈ s, atom n a c (p x) =
    stack n a (fun i => ∑ x ∈ s, min (p x) (c i)) := by
  unfold atom stack
  rw [sum_comm]
  simp_rw [mul_sum]

theorem threshold_prefix (B B' : ℝ → ℝ) (r : ℕ → ℝ) (u t : ℝ)
    (ht : t ≤ u) (h : Monotone B) (h' : ∀ x, B x ≤ B' x)
    (hc : ∀ i, i < n → B (c (i+1)) = min (r (i+1)) (B u))
    (ha : ∀ i, i < n → a (i+1) ≤ a i) :
    stack n a (fun i => min (r i) (B t)) ≤
    stack n a (fun i => B' (min (c i) t)) := by
  unfold stack
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (ha i (mem_range.mp hi)))
  apply le_trans _ (h' _)
  rw [h.map_min,hc i (mem_range.mp hi),min_assoc,min_eq_right (h ht)]

theorem parent_lift (h : PairLaw p q)
    (hw : ∀ i, i < n → a (i+1) ≤ a i) (t : ℝ) :
    (∑ x, p x * stack n a (fun i => clipped (min t (c i)) (q x))) ≤
      stack n a (fun i => clipped (min t (c i)) p) := by
  unfold stack
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  have e := mul_le_mul_of_nonneg_left (shrink h (min t (c (i+1))))
    (sub_nonneg.mpr (hw i (mem_range.mp hi)))
  rw [mul_sum] at e
  refine le_trans (le_of_eq ?_) e
  apply sum_congr rfl
  intro x _
  ring

end Ranked
end Reveal
