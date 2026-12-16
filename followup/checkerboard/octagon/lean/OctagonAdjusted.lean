import OctagonCorrection
import OctagonMass

namespace CheckSquare
open Board Board.Grid Board.Profile Prellberg
noncomputable section

def original (u : Profile) (n : ℕ) (e : ℤ) :=
  gridPrices n e (expandFee fun t => u.priceP t/u.target)
    (expandFee fun t => u.priceQ t/u.target)

def intensity (n b : ℕ) := steep ((b:ℝ)/n)/n

def adjusted (u : Profile) (n : ℕ) (e : ℤ) (m b : ℕ) (i : Fin 4) (k : ℤ) : ℝ :=
  original u n e i k + intensity n b * bill n e m b i k

variable {u : Profile} {r : Root} {n m b : ℕ} {e : ℤ}

structure Band (r : Root) (n m b : ℕ) : Prop where
  pos : 1 ≤ n
  small : (b:ℝ)/n ≤ 0.4
  lo : (m:ℝ)-1 ≤ n*(alpha r/2)
  hi : (n:ℝ)*(alpha r/2) ≤ m

theorem Band.nn (h : Band r n m b) : 0 ≤ intensity n b := by
  have hs := (steep_range (by positivity) h.small).1
  exact div_nonneg (by linarith) (by positivity)

theorem original_nn (u : Profile) (n : ℕ) (e : ℤ) : ∀ i k, 0 ≤ original u n e i k :=
  grid_pos (fun _ => div_nonneg (u.posP _) u.posTarget.le)
    (fun _ => div_nonneg (u.posQ _) u.posTarget.le)

theorem original_eq (u : Profile) (n : ℕ) (e : ℤ) (i : Fin 4) (hi : 2 ≤ i.val)
    (k : ℤ) :
    original u n e i k =
      u.priceP (1 - |((2*k+lineShift n e i:ℤ):ℝ)|/n)/u.target := by
  unfold original gridPrices
  rw [if_neg (not_lt.mpr hi)]
  unfold expandFee
  have a : ((k:ℝ)+shift n e i)/radius n = ((2*k+lineShift n e i:ℤ):ℝ)/n := by
    rcases (show i=2 ∨ i=3 by omega) with rfl|rfl <;>
      simp +decide [shift,lineShift,center,radius] <;> ring
  rw [a,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem adjusted_nn (hu : u.Exact r) (h : Band r n m b) (e : ℤ) :
    ∀ i k, 0 ≤ adjusted u n e m b i k := by
  intro i k
  unfold adjusted bill
  have hp := original_nn u n e i k
  split
  · simpa using hp
  rename_i hi
  let z := 2*k+lineShift n e i
  rcases lt_or_ge |z| (m:ℤ) with hz|hz
  · rw [original_eq u n e i (by omega) k]
    have nn : 0 < (n:ℝ) := by have := h.pos; positivity
    obtain ⟨a,c,d⟩ := inside_cost hz b
    have p : (-correction m b z)/(n:ℝ) ≤ 1-|(z:ℝ)|/n-u.p := by
      have l := h.lo
      unfold alpha at l
      rw [hu.parameter] at l
      rw [show 1-|(z:ℝ)|/n-u.p = ((n:ℝ)*(1-u.p)-|(z:ℝ)|)/n by field_simp;ring]
      exact div_le_div_of_nonneg_right (by linarith only [l,d]) nn.le
    have w := price_lower hu (sub_le_self _ (by positivity))
      (div_nonneg a nn.le) (div_le_div_of_nonneg_right c nn.le) h.small p
    change 0 ≤ u.priceP (1-|(z:ℝ)|/n)/u.target + steep ((b:ℝ)/n)/n * correction m b z
    simp only [div_eq_mul_inv] at w ⊢
    linarith only [w]
  exact add_nonneg hp (mul_nonneg h.nn (outside_cost hz b).1)

theorem corrected_line (h : Band r n m b) (z : ℤ) :
    (if |z| < (m:ℤ) then -intensity n b * b else intensity n b * b) ≤
    1.46*max 0 (|(z:ℝ)|/n-alpha r/2)+intensity n b*correction m b z := by
  let y := max 0 (|(z:ℝ)|/n-alpha r/2)
  have y0 : 0 ≤ y := le_max_left _ _
  split
  · rename_i hz
    have a := mul_le_mul_of_nonneg_left (inside_cost hz b).2.1 h.nn
    linarith only [y0,a]
  rename_i hz
  have nn : 0 < (n:ℝ) := by have := h.pos; positivity
  have b0 : (|(z:ℝ)|-m)/(n:ℝ) ≤ y := by
    refine le_trans ?_ (le_max_right _ _)
    rw [sub_div]
    linarith only [(le_div_iff₀ nn).mpr
      (show alpha r/2 * (n:ℝ) ≤ m by linarith only [h.hi])]
  have q : intensity n b*(|(z:ℝ)|-m) ≤ 1.46*y := by
    have p := (steep_range (by positivity) h.small)
    have t := (mul_le_mul_of_nonneg_left b0 (show 0 ≤ steep ((b:ℝ)/n)
      by linarith [p.1])).trans (mul_le_mul_of_nonneg_right p.2 y0)
    unfold intensity
    simp only [div_eq_mul_inv] at t ⊢
    linarith only [t]
  linarith only [q,mul_le_mul_of_nonneg_left (outside_cost (le_of_not_gt hz) b).2 h.nn]

theorem new_cost (hu : u.Exact r) (h : Band r n m b) (q : Site n e) :
    1 - (if inside n m q.val then 2*intensity n b*b else 0) ≤
      cost4 (adjusted u n e m b) e q.val.1 q.val.2 := by
  let a := q.val.1+q.val.2+1-(n:ℤ)
  let c := q.val.1-q.val.2
  have par := (Finset.mem_filter.mp q.property).2
  have i : 2*((q.val.1+q.val.2-e)/2)+lineShift n e 2 = a := by
    simp only [lineShift,if_true]
    unfold a
    omega
  have j : 2*((q.val.1-q.val.2-e)/2)+lineShift n e 3 = c := by
    simp [lineShift,c]
    omega
  have v : cost4 (adjusted u n e m b) e q.val.1 q.val.2 =
      cost4 (original u n e) e q.val.1 q.val.2 +
      intensity n b * (correction m b a+correction m b c) := by
    unfold cost4 adjusted bill
    simp +decide [i,j]
    ring
  have w := siteCost hu h.pos q
  rw [tail_eq] at w
  change 1+1.46*tail (alpha r) n q.val ≤ cost4 (original u n e) e q.val.1 q.val.2 at w
  have l := corrected_line h a
  have g := corrected_line h c
  have y : tail (alpha r) n q.val =
      max 0 (|(a:ℝ)|/n-alpha r/2)+max 0 (|(c:ℝ)|/n-alpha r/2) := by simp [a,c,tail]
  rw [y] at w
  rw [v]
  have d : inside n m q.val ↔ |a| < (m:ℤ) ∧ |c| < (m:ℤ) := Iff.rfl
  simp only [d]
  have z : 0 ≤ intensity n b*b := mul_nonneg h.nn (Nat.cast_nonneg b)
  by_cases p : |a| < (m:ℤ) <;> by_cases f : |c| < (m:ℤ) <;>
    simp only [p,f,if_true,if_false,true_and,false_and] at l g ⊢ <;>
    linarith only [l,g,w,z]

end
end CheckSquare
