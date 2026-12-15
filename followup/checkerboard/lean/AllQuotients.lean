import Exceptions
/-! A single estimate, also recording a bound on the cost of extra blocks. -/
namespace Rectangle
open Finset Board Prellberg
noncomputable section

variable {q p r : ℕ} {e : ℤ} {S : Finset Pt}

private lemma low_modulus (h : Setup q p r e S) (o : Root)
    (small : p<9) (hp : 2 ≤ p) (s : q=4 ∨ q=5) (he : e=0 ∨ e=1) :
    (S.card:ℝ) ≤ ((q*p+r:ℕ):ℝ)*alpha o-(p:ℝ)*loss q := by
  have k := h.small
  set n := q*p+r
  have g : 6 ≤ n ∧ n ≤ 48 := by
    unfold n
    rcases s with rfl|rfl <;> omega
  have z := gap_four (r:=o) (by omega : 1 ≤ n) he (by omega)
    h.sub (indicator h.sub h.cap)
  have upper : 26*S.card < 41*n := by
    have t : (n:ℝ)*alpha o < (n:ℝ)*(41/26) :=
      mul_lt_mul_of_pos_left (by linarith [(alpha_range o).2]) (by exact_mod_cast (by omega : 0<n))
    have b : 26*(S.card:ℝ) < 41*(n:ℝ) := by
      linarith only [t,z,show 0 ≤ 1/(3000*Real.sqrt (n:ℝ)) by positivity]
    exact_mod_cast b
  have m : 26*(S.card:ℝ)+1 ≤ 41*(n:ℝ) := by exact_mod_cast (show 26*S.card+1 ≤ 41*n by omega)
  have a := mul_le_mul_of_nonneg_left (show (1.5768:ℝ) ≤ alpha o by linarith [(alpha_range o).1])
    (show (0:ℝ) ≤ n by positivity)
  have c := mul_le_mul_of_nonneg_left (loss_le q) (show (0:ℝ) ≤ p by positivity)
  have d : (p:ℝ)<9 := by exact_mod_cast small
  have f : (n:ℝ)≤48 := by exact_mod_cast g.2
  linarith only [m,a,c,d,f]

lemma Setup.estimate (h : Setup q p r e S) (o : Root) (hp : 2 ≤ p)
    (hq : 1 ≤ q) (he : e=0 ∨ e=1) {u : ℝ} (hu : 0 ≤ u)
    (b : ((blocks p S).card:ℝ) ≤ p+u) :
    (S.card:ℝ) ≤ ((q*p+r:ℕ):ℝ)*alpha o-(p:ℝ)*loss q+q*alpha o*u := by
  have a : (1.5768:ℝ) ≤ alpha o := by linarith [(alpha_range o).1]
  have ap : 0 ≤ alpha o := by linarith
  have d := mul_le_mul_of_nonneg_left (loss_le q) (show (0:ℝ) ≤ p by positivity)
  have sm : (r:ℝ) < p := by exact_mod_cast h.small
  have nn : 0 ≤ (r:ℝ) := by positivity
  have price := mul_le_mul_of_nonneg_left a (show 0 ≤ ((q*p+r:ℕ):ℝ) by positivity)
  have charge := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (show 0 ≤ (q:ℝ) by positivity)) hu
  by_cases one : q=1
  · subst q
    obtain ⟨w,v⟩ := h.one
    push_cast at price charge ⊢
    linarith only [w,v,price,charge,d,sm,nn,b,hu]
  by_cases s : q=4 ∨ q=5
  · by_cases lo : p<9
    · exact (low_modulus h o lo hp s he).trans (le_add_of_nonneg_right (by positivity))
    have big : 9 ≤ (p:ℝ) := by exact_mod_cast le_of_not_gt lo
    rcases s with rfl|rfl
    · push_cast at price charge ⊢
      linarith only [h.four o,price,charge,d,sm,b,hu,big]
    · push_cast at price charge ⊢
      linarith only [h.five o,price,charge,d,nn,b,hu,big]
  have bnd := h.regular o (by omega) s
  have qa : 0 ≤ (q:ℝ)*alpha o-loss q := by
    have d' := mul_le_mul_of_nonneg_left a (show 0 ≤ (q:ℝ) by positivity)
    linarith only [d',loss_le q,show 1 ≤ (q:ℝ) by exact_mod_cast hq]
  have hb := mul_le_mul_of_nonneg_right b qa
  push_cast
  linarith only [bnd,hb,mul_nonneg (loss_pos q).le hu]

#print axioms Setup.estimate
end
end Rectangle
