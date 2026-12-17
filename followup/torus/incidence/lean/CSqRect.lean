import CSqBudget
import CSqCharts
/-! Supersaturation on rectangles whose aspect ratio is a prime power. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

variable {J : ℕ}

def factor (p a k J : ℕ) : ℝ := (1+2*(1+(k:ℝ))/(J:ℝ))*(p:ℝ)^a

lemma Bundle.total (A : Bundle h) (hp : p.Prime) (hc : p.Coprime h) (hk : 0 < k)
    (a J : ℕ) (S : Board) :
    A.applyTo (fixedCost p a k J (good (p^(a+k)*h) (p^a*h) S)) ≤
      A.F.dirs.card * factor p a k J * S.card := by
  have c := hc.pow_left (a+k)
  have d : p^a ∣ p^(a+k) := pow_dvd_pow _ (Nat.le_add_right _ _)
  have u := A.parts (ax p a k) c d S
  have v := A.parts (bx p a k) c d S
  rw [ax_size,Nat.cast_pow] at u
  have w : ((bx p a k).dirs.card:ℝ) ≤ k*(p:ℝ)^a := by exact_mod_cast bx_cap hp a hk
  unfold fixedCost
  rw [Bundle.multiply]
  have hv := v.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right w (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left u (by positivity))
    (mul_le_mul_of_nonneg_left hv (by positivity))) (le_of_eq (by unfold factor;ring))

theorem rectangular (hp : p.Prime) (hc : p.Coprime h) (hh : 0 < h) (a : ℕ)
    (hk : 0 < k) (hJ : 0 < J) (S : Board) :
    (S.card:ℝ) ≤ h * ((1+2*(1+(k:ℝ))/(J:ℝ))*(p:ℝ)^a) +
      h.divisors.card * Real.sqrt ((p:ℝ)^(J-1) *
        (S.card+(bad (p^(a+k)*h) (p^a*h) S).card:ℝ)) := by
  obtain ⟨A⟩ := exists_bundle h hh
  refine A.overlap (L:=factor p a k J) hh _ (Nat.cast_nonneg _) (Real.sqrt_nonneg _) (by unfold factor; positivity) ?_
    (A.total hp hc hk a J S)
  intro d hd dh
  have hu := (square_lower S hd).trans ((blend_lower hp (hc.symm.of_dvd_left dh) hJ a S).trans
    (blended_cost hp a k (p^(a+k)*h) (p^a*h) hJ S d))
  rw [damage_card,Nat.cast_add] at hu
  exact estimate (cost_nonneg _ _ _ _ _ _) (Real.sqrt_nonneg _) (by positivity) hu
    (Real.sq_sqrt (by positivity)).symm.le

theorem cap_rectangular (hp : p.Prime) (hc : p.Coprime h) (hh : 0 < h) (a : ℕ)
    (hk : 0 < k) (hJ : 0 < J) (S : Board)
    (hs : NoThree (↑(p^(a+k)*h:ℕ)) (↑(p^a*h:ℕ)) S) :
    (S.card:ℝ) ≤ h * ((1+2*(1+(k:ℝ))/(J:ℝ))*(p:ℝ)^a) +
      h.divisors.card * Real.sqrt ((p:ℝ)^(J-1) * S.card) := by
  simpa only [bad_empty hs,card_empty,Nat.cast_zero,add_zero] using rectangular hp hc hh a hk hJ S

end
end TorusCount
