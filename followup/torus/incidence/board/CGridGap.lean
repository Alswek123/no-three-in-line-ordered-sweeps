import CGridAxis
/-! The projected support must have a fixed relative surplus throughout each comparison range. -/
namespace TorusCount
open TorusSix Finset Prellberg
noncomputable section
open scoped Classical
variable {p a q r L d h n m k : ℕ} {e : ℤ} {S : Board}

open Board

structure Choice (L q : ℕ) : Prop where
  room : 32 ≤ q
  ratio : 3*L ≤ q
  loss : 3*(L:ℝ) < q * Rectangle.loss L

lemma choice (L : ℕ) : ∃ q : ℕ, Choice L q := by
  obtain ⟨b,hb⟩ := exists_nat_gt (3*(L:ℝ) / Rectangle.loss L)
  refine ⟨b+3*L+32,⟨by omega,by omega,?_⟩⟩
  exact (div_lt_iff₀ (Rectangle.loss_pos _)).mp
    (hb.trans_le (by exact_mod_cast (show b ≤ b+3*L+32 by omega)))

def near (z : ℝ) (n q : ℕ) (S : Board) : Prop :=
  n*z ≤ (S.card:ℝ)+(n:ℝ)/q

lemma tall (o : Root) (hc : Choice L q) (hs : near (alpha o) n q S) :
    3*n ≤ 2*S.card := by
  have hr : (32:ℝ) ≤ q := by exact_mod_cast hc.room
  have he := div_le_div_of_nonneg_left (Nat.cast_nonneg n) (show (0:ℝ) < 32 by norm_num) hr
  have ht : (3:ℝ)*n ≤ 2*S.card := by
    unfold near at hs
    linarith only [hs,he,mul_le_mul_of_nonneg_left
      (show (1.57:ℝ) ≤ alpha o by linarith [(alpha_range o).1]) (Nat.cast_nonneg n)]
  exact_mod_cast ht

lemma almost_all (o : Root) (hc : Choice L q) (hL : 0 < L)
    (hw : (m:ℝ) ≤ (alpha o - 1/L)*n) (hs : near (alpha o) n q S) :
    (q+1)*m ≤ q*S.card := by
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0<q by have := hc.room;omega)
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hh : 3*(L:ℝ) ≤ q := by exact_mod_cast hc.ratio
  have h3 : 3*(n:ℝ) ≤ q*((1/(L:ℝ))*n) := by
    rw [← mul_assoc _ (1/(L:ℝ))]
    exact mul_le_mul_of_nonneg_right (by rw [← mul_div_assoc,mul_one,le_div_iff₀ hl];exact hh)
      (Nat.cast_nonneg _)
  have hm : (m:ℝ) ≤ 2*n :=
    hw.trans (mul_le_mul_of_nonneg_right
      (by linarith [(alpha_range o).2,show (0:ℝ) ≤ 1/L by positivity]) (Nat.cast_nonneg _))
  unfold near at hs
  have hu := mul_le_mul_of_nonneg_left hs hq.le
  rw [mul_add,mul_div_cancel₀ _ hq.ne'] at hu
  have hv : ((q:ℝ)+1)*m ≤ q*(S.card:ℝ) := by
    linarith only [hu,h3,hm,mul_le_mul_of_nonneg_left hw hq.le]
  exact_mod_cast hv

lemma loss_monotone (h : d ≤ L) : Rectangle.loss L ≤ Rectangle.loss d := by
  apply one_div_le_one_div_of_le
  · positivity
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by gcongr)) (by norm_num)

lemma odd_blocks (o : Root) (hc : Choice L q) (hm : 3 ≤ m) (le : m ≤ n) (odd : m%2=1)
    (low : n ≤ L*m) (he : e=0 ∨ e=1) (sub : S ⊆ cells n e) (ok : Rectangle.lines S)
    (hs : near (alpha o) n q S) : (q+1)*m ≤ q*(support m S).card := by
  have hm' : 0 < m := by omega
  have ha : 0 ≤ alpha o := by linarith [(alpha_range o).1]
  have hq : (0:ℝ) < q := by exact_mod_cast (show 0<q by have := hc.room;omega)
  have div : n/m ≤ L := (Nat.div_le_iff_le_mul hm').mpr (by omega)
  have ls := loss_monotone div
  have hu : 3*(n:ℝ) < (q:ℝ)*((m:ℝ)*Rectangle.loss (n/m)) := by
    have hi : (n:ℝ) ≤ L*(m:ℝ) := by exact_mod_cast low
    have hb := mul_lt_mul_of_pos_right hc.loss (show (0:ℝ)<m by exact_mod_cast hm')
    have hf := mul_le_mul_of_nonneg_left ls (show (0:ℝ)≤q*m by positivity)
    linarith only [hi,hb,hf]
  by_contra! h
  have bd : ((Rectangle.blocks m S).card:ℝ) ≤ (m:ℝ)+(m:ℝ)/q := by
    have hh : (q:ℝ)*(Rectangle.blocks m S).card ≤ ((q:ℝ)+1)*m := by
      change q*(Rectangle.blocks m S).card < (q+1)*m at h
      exact_mod_cast h.le
    apply le_of_mul_le_mul_left _ hq
    rw [mul_add,mul_div_cancel₀ _ hq.ne']
    linarith only [hh]
  have gap := Rectangle.modular_four o hm le odd he sub ok (by positivity) bd
  have cap : ((n/m:ℕ):ℝ)*(m:ℝ) ≤ n := by exact_mod_cast Nat.div_mul_le_self n m
  have add : q*(((n/m:ℕ):ℝ)*alpha o*((m:ℝ)/q)) ≤ 2*(n:ℝ) := by
    rw [mul_left_comm, mul_div_cancel₀ _ hq.ne',mul_right_comm,mul_comm _ (alpha o)]
    exact mul_le_mul (by linarith [(alpha_range o).2]) cap (by positivity) (by norm_num)
  unfold near at hs
  have hv := mul_le_mul_of_nonneg_left hs hq.le
  rw [mul_add,mul_div_cancel₀ _ hq.ne'] at hv
  linarith only [mul_le_mul_of_nonneg_left gap hq.le,hv,add,hu]

end
end TorusCount
