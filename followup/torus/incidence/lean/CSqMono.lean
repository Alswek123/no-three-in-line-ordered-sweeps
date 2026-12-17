import Mathlib.Data.Nat.Factorization.Basic
import CSqRect
import CSqParity
import CSqBound
/-! Explicit square and checkerboard bounds for all moduli, including both parities. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

variable {J : ℕ} {e : ℤ}

lemma change_side (hk : k ∣ n) (hn : 0 < n) : k.divisors.card ≤ n.divisors.card := by
  apply card_le_card
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hk,hn.ne'⟩

theorem two_by_one (hn : 0 < n) (hJ : 0 < J) (S : Board) :
    (S.card:ℝ) ≤ (1+4/(J:ℝ))*n + n.divisors.card *
      Real.sqrt (2^(J-1)*((S.card:ℝ)+(bad (2*n) n S).card)) := by
  obtain ⟨a,h,h2,hmem⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' 2 (by decide)
  have hh : 0 < h := Nat.pos_of_ne_zero (by intro he;rw [he,mul_zero] at hmem;omega)
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr h2
  have hd := change_side (show h ∣ n from hmem.symm ▸ dvd_mul_left _ _) hn
  have ht := rectangular Nat.prime_two hc hh a (k:=1) (by decide) hJ S
  have hl : 2^(a+1)*h=2*n := by rw [pow_succ',mul_assoc,hmem]
  rw [hl,← hmem] at ht
  push_cast at ht
  have hx : (h:ℝ)*((1+2*(1+(1:ℝ))/J)*2^a) = (1+4/(J:ℝ))*n := by
    rw [hmem]
    push_cast
    ring
  rw [hx] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hd) (Real.sqrt_nonneg _)))

theorem colour_bound (hn : 0 < n) (hJ : 0 < J) (he : Mono S e) :
    (S.card:ℝ) ≤ (1+4/(J:ℝ))*n + n.divisors.card *
      Real.sqrt (2^(J-1)*((S.card:ℝ)+(bad (2*n) (2*n) S).card)) := by
  have ht := two_by_one hn hJ (S.image (pack e))
  rw [pack_count he] at ht
  exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (by exact_mod_cast fewer he n)) (by positivity))) (Nat.cast_nonneg _)))

theorem cap_colour (hn : 0 < n) (hJ : 0 < J) (he : Mono S e)
    (hs : NoThree (↑(2*n:ℕ)) (↑(2*n:ℕ)) S) :
    (S.card:ℝ) ≤ (1+4/(J:ℝ))*n + n.divisors.card * Real.sqrt (2^(J-1)*S.card) := by
  simpa only [bad_empty hs,card_empty,Nat.cast_zero,add_zero] using colour_bound hn hJ he

end
end TorusCount
