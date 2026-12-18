import GridNearby

namespace GridDensity
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def score (b s t : Finset Site) (f : Site → ℚ) : ℚ :=
  ∑ z ∈ b, (2*f z*(hits s t z:ℚ) - f z ^ 2)

lemma count_all (b s t : Finset Site) (cov : Covers b s t) :
    ∑ z ∈ b, (hits s t z:ℚ) = (t.card:ℚ)*s.card := by
  have g : ∑ z ∈ b, hits s t z = t.card*s.card := by
    unfold hits
    rw [sum_comm]
    have eq (a : Site) (ha : a ∈ t) : b.filter (fun z => z-a ∈ s) = moved s a := by
      ext z
      rw [mem_filter,mem_moved]
      constructor
      · exact And.right
      · intro h
        exact ⟨by simpa using cov (z-a) h a ha, h⟩
    calc
      _ = ∑ _a ∈ t, s.card := by
        apply sum_congr rfl
        intro a ha
        rw [← sum_filter,eq _ ha]
        simp [moved_card]
      _ = _ := by simp
  exact_mod_cast g

lemma score_drop (b s t r : Finset Site) (cov : Covers b s t) (sub : r ⊆ s)
    (f : Site → ℚ) (C : ℚ) (top : ∀ z ∈ b, f z ≤ C) :
    score b s t f - score b r t f ≤
      2*C*t.card*((s.card:ℚ)-r.card) := by
  have cov' : Covers b r t := fun x hx => cov _ (sub hx)
  unfold score
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ z ∈ b, 2*C*((hits s t z:ℚ)-hits r t z) := by
      apply sum_le_sum
      intro z hz
      have h : hits r t z ≤ hits s t z := by
        refine sum_le_sum fun a _ => ?_
        split_ifs with h1 h2 h3
        · exact le_rfl
        · exact False.elim (h2 (sub h1))
        · exact Nat.zero_le _
        · exact le_rfl
      have p : (hits r t z:ℚ) ≤ hits s t z := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.mpr (top z hz)) (sub_nonneg.mpr p)]
    _ = _ := by
      rw [← mul_sum,sum_sub_distrib,count_all b s t cov,count_all b r t cov']
      ring

lemma score_if_few (b s t : Finset Site) (cov : Covers b s t)
    (poor : ¬ Many s t) (f : Site → ℚ) :
    score b s t f ≤ (t.card:ℚ)*(t.card*24 + (s.card:ℚ)) := by
  have h : ∑ z ∈ b, (hits s t z)^2 ≤ t.card*(t.card*24 + s.card) := by
    rw [square_hits b s t cov]
    exact sum_limit s t poor
  calc
    _ ≤ ∑ z ∈ b, (hits s t z:ℚ)^2 := by
      apply sum_le_sum
      intro z _
      nlinarith [sq_nonneg ((hits s t z:ℚ) - f z)]
    _ ≤ _ := by exact_mod_cast h

end GridDensity
