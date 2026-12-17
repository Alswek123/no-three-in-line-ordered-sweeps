import CSqShrink
/-! Average the lower bounds at J consecutive depths to reduce the cost of the second family. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

variable {J : ℕ}

def shortWt (p j : ℕ) (e : Pair) : ℝ := used p j e + pointWt p j e

def blend (p a J : ℕ) (e : Pair) : ℝ :=
  if a < J then shortWt p a e else (∑ j ∈ range J, shortWt p j e)/(J:ℝ)

lemma blend_le (hp : p.Prime) (k a : ℕ) (hJ : 0 < J) (e : Pair) :
    blend p a J e ≤ (1+2/(J:ℝ))*(ax p a k).w e.1 e.2 + (2/(J:ℝ))*(bx p a k).w e.1 e.2 := by
  have hj : (0:ℝ) < J := by exact_mod_cast hJ
  unfold blend
  split
  · refine (used_final hp k a e).trans ?_
    rw [add_mul,one_mul,add_assoc]
    exact le_add_of_nonneg_right (by unfold Frame.w; positivity)
  · rename_i h
    have ha : J ≤ a := le_of_not_gt h
    have hu : (∑ j ∈ range J, used p j e) ≤ J * (ax p a k).w e.1 e.2 := by
      have hv := sum_le_card_nsmul (range J) (fun j => used p j e)
        ((ax p a k).w e.1 e.2)
        (fun j ht => used_le hp k ((mem_range.mp ht).le.trans ha) e)
      simpa only [card_range,nsmul_eq_mul] using hv
    have hw := geo_w hp k ha e
    unfold shortWt
    rw [sum_add_distrib]
    refine le_trans (div_le_div_of_nonneg_right (add_le_add hu hw) hj.le) ?_
    exact le_of_eq (by field_simp;ring)

lemma blend_small (hp : p.Prime) (a J : ℕ) (e : Pair) :
    blend p a J e ≤ (p:ℝ)^(J-1) := by
  have ht : ∀ j ∈ range J, shortWt p j e ≤ (p:ℝ)^(J-1) := by
    intro j hj
    have h := mem_range.mp hj
    exact (used_small hp j e).trans
      (by exact_mod_cast Nat.pow_le_pow_right hp.pos (show j ≤ J-1 by omega))
  unfold blend
  split
  · rename_i h; exact ht a (mem_range.mpr h)
  by_cases hJ : J=0
  · subst J; simp
  have hb := sum_le_card_nsmul (range J) _ _ ht
  rw [card_range,nsmul_eq_mul,mul_comm] at hb
  exact (div_le_iff₀ (by positivity : (0:ℝ)<J)).mpr hb

lemma blend_lower (hp : p.Prime) (hc : d.Coprime p) (hJ : 0 < J) (a : ℕ) (S : Board) :
    energy S (residue d d) ≤ counted (blend p a J) S d := by
  have hs : ∀ j, energy S (residue d d) ≤ counted (shortWt p j) S d := by
    intro j
    simp only [counted,shortWt,sum_add_distrib]
    exact telescope hc hp S j
  unfold blend
  by_cases ha : a < J
  · simp only [if_pos ha]; exact hs a
  simp only [if_neg ha,counted,div_eq_mul_inv,← sum_mul]
  have he : (∑ _ ∈ range J, energy S (residue d d)) = energy S (residue d d) * J := by
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm]
  rw [← div_eq_mul_inv,sum_comm,le_div_iff₀ (by positivity : (0:ℝ) < J),← he]
  apply sum_le_sum
  intro j _
  exact hs j

end
end TorusCount
