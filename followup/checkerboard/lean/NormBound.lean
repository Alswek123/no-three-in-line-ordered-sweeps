import NormIdentity
namespace Board.Cubic
noncomputable section

theorem t_window (r : Root) : 4.576 ≤ r.t+4 ∧ r.t+4 ≤ 4.577 := by
  have h := r.lo
  have k := r.hi
  norm_num [B,H,L] at h k
  constructor <;> linarith

theorem coeffs {t : ℝ} (h : 4.576 ≤ t ∧ t ≤ 4.577) :
    |8*(3*t^2-24)| ≤ 312 ∧ |57*t-108| ≤ 153 ∧ |17*t+10| ≤ 88 ∧
    |3249*t^2+6156*t-66312| ≤ 30000 ∧ |1938*t^2+1266*t-48672| ≤ 2300 ∧
    |289*t^2-170*t-6836| ≤ 1563 := by
  obtain ⟨lo,hi⟩ := h
  have a := pow_le_pow_left₀ (by norm_num) lo 2
  have b := pow_le_pow_left₀ (by linarith : 0 ≤ t) hi 2
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem triple {a b c X Y Z p q s L M N : ℝ}
    (ha : |a| ≤ p) (hb : |b| ≤ q) (hc : |c| ≤ s)
    (hx : |X| ≤ L) (hy : |Y| ≤ M) (hz : |Z| ≤ N) :
    |a*X+b*Y+c*Z| ≤ p*L+q*M+s*N := by
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul ha hx (abs_nonneg _) ((abs_nonneg _).trans ha)
  · rw [abs_mul]
    exact mul_le_mul hb hy (abs_nonneg _) ((abs_nonneg _).trans hb)
  · rw [abs_mul]
    exact mul_le_mul hc hz (abs_nonneg _) ((abs_nonneg _).trans hc)

theorem bounds (t n D E U : ℝ) (h : 4.576 ≤ t ∧ t ≤ 4.577)
    (hn : 0 ≤ n) (hu : U ≤ n/1000) (hd : |D| ≤ 6*U) (he : |E| ≤ 300*U) :
    |big t n D E| ≤ 350*n ∧ |small t D E| ≤ 146000000*U^2 := by
  obtain ⟨a,b,c,d,e,f⟩ := coeffs h
  constructor
  · rw [show big t n D E = 8*(3*t^2-24)*n+(57*t-108)*D+(17*t+10)*E by unfold big; ring]
    have x := triple a b c (show |n| ≤ n by rw [abs_of_nonneg hn]) hd he
    linarith only [x,hn,hu]
  have xd : |D^2| ≤ (6*U)^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have xe : |E^2| ≤ (300*U)^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) he 2
  have xm : |D*E| ≤ 6*U*(300*U) := by
    rw [abs_mul]
    exact mul_le_mul hd he (abs_nonneg _) ((abs_nonneg _).trans hd)
  unfold small
  rw [mul_assoc (1938*t^2+1266*t-48672)]
  linarith only [triple d e f xd xm xe,sq_nonneg U]

theorem obstruction {u : Profile} {r : Root} (a : u.Exact r)
    {n : ℕ} (hn : 1 ≤ n) (k j : ℕ) (U : ℝ)
    (hd : |n*alpha r-k| ≤ 6*U) (he : |(j:ℝ)-n*u.gamma| ≤ 300*U) :
    1 < 2700^2*(n:ℝ)*U^2 := by
  have nn : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_cases h : U ≤ n/1000
  · obtain ⟨b,c⟩ := bounds _ _ _ _ _ (t_window r) (by positivity : (0:ℝ) ≤ n) h hd he
    have t := mul_le_mul b c (abs_nonneg _) (by positivity)
    rw [← abs_mul,identity a,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 7218)] at t
    linarith only [t,nonzero hn k j,mul_nonneg (show 0 ≤ (n:ℝ) by positivity) (sq_nonneg U)]
  have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/1000)
    (by linarith only [nn,h] : (1:ℝ)/1000 ≤ U) 2
  linarith only [q,mul_le_mul_of_nonneg_right nn (sq_nonneg U)]

end
end Board.Cubic
