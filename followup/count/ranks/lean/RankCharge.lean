import RankClip

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! Expected potential drop for arbitrary finite prediction laws.
The event may be any subset of the pairs made impossible. -/
variable {V : Type} [Fintype V] {p : V → ℝ} {q : V → V → ℝ}
  {c : ℝ}

def clipped (c : ℝ) (p : V → ℝ) : ℝ := ∑ x, min (p x) c
def potential (c : ℝ) (p : V → ℝ) : ℝ := ∑ x, cap c (p x)
def charge (c : ℝ) (p : V → ℝ) (B : V → V → ℝ) : ℝ :=
  ∑ x, ∑ y, p x*(B x y * min (p y) c)

theorem shrink (h : PairLaw p q) (c : ℝ) :
    ∑ x, p x * clipped c (q x) ≤ clipped c p := by
  unfold clipped
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  apply le_min
  · rw [← h.marginal y]
    apply sum_le_sum
    exact fun x _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (h.nonneg x)
  · calc
      _ ≤ ∑ x, p x * c := sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (min_le_right _ _) (h.nonneg x)
      _ = c := by rw [← sum_mul,h.unit,one_mul]

theorem identity (h : PairLaw p q) (c : ℝ) (y : V) :
    cap c (p y) - ∑ x, p x * cap c (q x y) =
      ∑ x, p x * gap c (p y) (q x y) := by
  simp only [gap,mul_sub,mul_add,← mul_assoc,sum_sub_distrib,sum_add_distrib,
    ← sum_mul,h.unit,h.marginal,one_mul,cap]

theorem cap_drop (h : PairLaw p q) (hc : 0 < c)
    (B : V → V → ℝ) (hb : ∀ x y, B x y ≤ 1)
    (hd : ∀ x y, B x y > 0 → q x y = 0) :
    charge c p B ≤ potential c p - ∑ x, p x * potential c (q x) := by
  unfold potential charge
  simp_rw [mul_sum]
  rw [sum_comm, sum_comm (s:=univ) (t:=univ)
      (f:=fun x y => p x * cap c (q x y)), ← sum_sub_distrib]
  apply sum_le_sum
  intro y _
  rw [identity h c y]
  apply sum_le_sum
  intro x _
  rcases (h.nonneg x).eq_or_lt with e|e
  · rw [← e,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ e.le
  by_cases u : B x y > 0
  · rw [hd x y u,deleted hc.le]
    exact mul_le_of_le_one_left (le_min (h.nonneg y) hc.le) (hb x y)
  have supp : p y = 0 → q x y = 0 := by
    intro hz
    have f := h.sym x y
    rw [hz,zero_mul] at f
    exact (mul_eq_zero.mp f).resolve_left e.ne'
  exact (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp u)
    (le_min (h.nonneg y) hc.le)).trans (tangent hc (h.nonneg y) (h.nn x y) supp)

end Ranked
end Reveal
