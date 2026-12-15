import ArcValuations

/-! Arithmetic after grouping in the grid application. -/
namespace PrimeArc.Grid

variable {M N p r t : ℤ}

theorem above (n : ℤ) (hm : M = N) (hn : 7*N ≤ 6*(p+1))
    (hp : 3*p ≤ 4*n) : 7*M ≤ 8*n+6 := by omega

theorem one_big (hn : 7*N ≤ 6*(p+1)) (hr : p ≤ 2*r)
    (w : M ≤ 2*N) : 7*M ≤ 8*(p+r)+12 := by omega

theorem one_repeat (a : M ≤ N+2*r) (b : M ≤ 2*(p+2)-N+r)
    (c : M ≤ 2*N) : 7*M ≤ 8*(p+r)+16 := by omega

lemma one_moment (D r : ℤ) (h : D^3-D ≤ 4*r*(r^2-1))
    (hr : D ≤ 2*r) (hd : 0 ≤ D) : 5*D ≤ 8*r := by
  by_contra! bad
  have pos : 0 ≤ r := by omega
  have low : 0 < 25*D^2+40*D*r+64*r^2 := by
    have ht : 1 ≤ D := by omega
    nlinarith [mul_nonneg hd pos, sq_nonneg r]
  have ht := mul_pos (show 0 < 5*D-8*r by omega) low
  have hr3 := mul_nonneg (sq_nonneg r) pos
  linarith only [ht,hr3,h,hr,pos]

theorem one_injective (hn : 7*N ≤ 6*(p+2)) (hm : 5*(M-N) ≤ 8*r)
    (c : M ≤ 2*N) : 43*M ≤ 48*(p+2+r) := by omega

def price (l : ℤ) := max (2*l-5) (-1)

theorem price_bound (l : ℤ) : 4*l ≤ 10+2*price l := by
  unfold price
  omega

theorem single (l : ℤ) (h : l ≤ 4) :
    price l ≤ 3 ∧ (l ≤ 3 → price l ≤ 1) := by
  unfold price
  omega

theorem pair (l k : ℤ) (hl : 1 ≤ l) (hk : 1 ≤ k) (h : l+k ≤ 6)
    (a : l ≤ 4) (b : k ≤ 4) :
    price l+price k ≤ 2 ∧ (l+k ≤ 4 → price l+price k ≤ 0) := by
  unfold price
  omega

theorem two_injective (hn : 7*N ≤ 6*(p+2)) (hr : 0 ≤ r)
    (h : 4*M ≤ 10*N+4*r+4*(p+2-N)) :
    7*M ≤ 8*(2*p+r)+32 := by omega

theorem two_big (hn : 7*N ≤ 6*(p+2)) (hr : p ≤ 2*r)
    (ht : t ≤ 2*(p+2-N)) (h : M ≤ 3*N+t) : 7*M ≤ 8*(2*p+r)+40 := by omega

theorem two_small (hp : 0 ≤ p) (hr : 0 ≤ r)
    (ht : t ≤ 2*(p+2-N)) (h : 9*M ≤ 20*N+10*r+10*t) :
    7*M ≤ 8*(2*p+r)+32 := by omega

lemma rectangle_identity (z : ℤ) :
    let q := z+7
    (12*q)^3-4*(12*q)*49-343*2*(q^3-q+(q+1)^3-(q+1)) =
      2*z*(z+7)*(178*z+1463) := by
  dsimp
  ring

lemma square_identity (z : ℤ) :
    let q := z+4
    (12*q+8)^3-4*(12*q+8)*49-343*4*((q+1)^3-(q+1)) =
      4*z*(89*z^2+903*z+2254) := by
  dsimp
  ring

theorem long_count (q : ℤ) (hq : 3 ≤ q) (ht : t ≤ 2*(p+2-N))
    (h : 7*M-8*r ≤ 8*q*N+4*q*t) : 7*M ≤ 8*(q*p+r)+16*q := by
  have u := mul_le_mul_of_nonneg_left ht (show 0 ≤ q by omega)
  linarith only [u,h]

end PrimeArc.Grid
