import GridShifts

namespace GridDensity
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000


def Many (s t : Finset Site) : Prop :=
  ∃ a ∈ t, ∃ d ∈ t, a ≠ d ∧ 25 ≤ mult s (a-d)

lemma sum_limit (s t : Finset Site) (poor : ¬ Many s t) :
    ∑ a ∈ t, ∑ d ∈ t, mult s (a-d) ≤ t.card * (t.card * 24 + s.card) := by
  calc
    _ ≤ ∑ _a ∈ t, (t.card * 24 + s.card) := by
      refine sum_le_sum fun a ha => ?_
      calc
        _ ≤ ∑ d ∈ t, (24 + if a = d then s.card else 0) := by
          refine sum_le_sum fun d hd => ?_
          by_cases h : a = d
          · subst d
            simp [mult_zero]
          · have u : ¬ 25 ≤ mult s (a-d) := fun hu => poor ⟨a,ha,d,hd,h,hu⟩
            simp only [if_neg h]
            omega
        _ = t.card * 24 + s.card := by
          simp [sum_add_distrib,ha]
    _ = _ := by simp

lemma numerics (s t : ℕ) (ht : 0 < t) (hs : 17*s ≤ 2*t) :
    10000 * (t * (t * 24 + s)) < 241186 * t^2 := by
  have h : 10000*(t*24+s) < 241186*t := by omega
  have u := Nat.mul_lt_mul_of_pos_left h ht
  calc
    _ = t * (10000*(t*24+s)) := by ring
    _ < t * (241186*t) := u
    _ = _ := by ring

theorem large_second (b s t : Finset Site) (cov : Covers b s t)
    (ht : 0 < t.card) (hs : 17*s.card ≤ 2*t.card)
    (h : 241186*t.card^2 ≤ 10000 * ∑ z ∈ b, (hits s t z)^2) :
    Many s t := by
  by_contra poor
  rw [square_hits b s t cov] at h
  exact (not_le_of_gt (numerics _ _ ht hs)) (h.trans (Nat.mul_le_mul_left _ (sum_limit s t poor)))

theorem large_score (b s t : Finset Site) (cov : Covers b s t)
    (ht : 0 < t.card) (hs : 17*s.card ≤ 2*t.card) (f : Site → ℚ)
    (h : 241186*(t.card:ℚ)^2 ≤ 10000 * ∑ z ∈ b, (2*f z*(hits s t z:ℚ) - f z ^ 2)) :
    Many s t := by
  apply large_second b s t cov ht hs
  have g : 241186*(t.card:ℚ)^2 ≤ 10000 * ∑ z ∈ b, (hits s t z:ℚ)^2 := by
    apply h.trans
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_) (by norm_num)
    nlinarith [sq_nonneg ((hits s t z:ℚ) - f z)]
  exact_mod_cast g

end GridDensity
