import CSqMono
/-! An explicit conversion from surplus points to damaged ordered pairs. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

variable {q N B : ℕ} {e : ℤ}

def scale (q : ℕ) : ℕ := (2*(q+1))^2 * 2^(8*q-1)

lemma convert_error {r x u y : ℝ} (hq : 0 < r)
    (hx : (r+1)*x ≤ r*u) (h : u ≤ (1+4/(8*r))*x + y) :
    u ≤ 2*(r+1)*y := by
  have h1 : 2*r*u ≤ (2*r+1)*x + 2*r*y := by
    have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*r by positivity)
    convert h2 using 1
    field_simp
    ring
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ r+1 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*r+1 by positivity)
  apply le_of_mul_le_mul_left _ hq
  linarith only [h2,h3]

lemma excess (hq : 0 < q)
    (hx : (q+1)*n ≤ q*N)
    (hs : (N:ℝ) ≤ (1+4/((↑(8*q:ℕ)):ℝ))*n +
      n.divisors.card * Real.sqrt (2^(8*q-1)*((N:ℝ)+B))) :
    N^2 ≤ scale q*n.divisors.card^2*(N+B) := by
  have h1 : ((q:ℝ)+1)*n ≤ q*(N:ℝ) := by exact_mod_cast hx
  rw [Nat.cast_mul,Nat.cast_ofNat] at hs
  have h2 := convert_error (by exact_mod_cast hq) h1 hs
  have h3 := pow_le_pow_left₀ (Nat.cast_nonneg N) h2 2
  rw [mul_pow, mul_pow (n.divisors.card:ℝ),Real.sq_sqrt (by positivity)] at h3
  have ht : (N:ℝ)^2 ≤ (2*((q:ℝ)+1))^2*2^(8*q-1)*
      n.divisors.card^2*((N:ℝ)+B) := h3.trans (le_of_eq (by ring))
  unfold scale
  exact_mod_cast ht

lemma surplus_square (hn : 0 < n) (hq : 0 < q) (hs : (q+1)*n ≤ q*S.card) :
    S.card^2 ≤ scale q*n.divisors.card^2*(S.card+(bad n n S).card) := by
  apply excess hq hs
  refine (square n hn S).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ?_) (Nat.cast_nonneg _)))
  · rw [add_mul,one_mul]
    exact le_add_of_nonneg_right (by positivity)
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

lemma surplus_colour (hn : 0 < n) (hq : 0 < q) (he : Mono S e)
    (hs : (q+1)*n ≤ q*S.card) :
    S.card^2 ≤ scale q*n.divisors.card^2*(S.card+(bad (2*n) (2*n) S).card) :=
  excess hq hs (colour_bound hn (by positivity) he)

end
end TorusCount
