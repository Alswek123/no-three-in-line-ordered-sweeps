import LargeAlmost

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

def slopeNum (p : Bi K) := -partX p
def cutNum (p : Bi K) :=
  xx K * partX p + yy K * partY p - cc (td p : K) * p

theorem slope_degree (p : Bi K) : td (slopeNum p) ≤ td p-1 := by
  rw [slopeNum,← zero_sub]
  exact (td_sub_le ..).trans (max_le (by simp) (pX_deg _))

theorem xterm (p : Bi K) (i j : ℕ) :
    ((xx K*partX p).coeff i).coeff j = (p.coeff i).coeff j * ↑j := by
  rw [xx,coeff_C_mul]
  cases j with
  | zero => simp
  | succ j => rw [coeff_X_mul,pX_coeff]

theorem yterm (p : Bi K) (i j : ℕ) :
    ((yy K*partY p).coeff i).coeff j = (p.coeff i).coeff j * ↑i := by
  cases i with
  | zero => simp [yy]
  | succ i => rw [yy,coeff_X_mul,pY_coeff]

theorem cut_degree (p : Bi K) : td (cutNum p) ≤ td p-1 := by
  rw [td_le]
  intro i j h
  rw [cutNum,coeff_sub,coeff_sub,coeff_add,coeff_add,xterm,yterm,cc,coeff_C_mul,coeff_C_mul]
  by_cases e : td p = i+j
  · rw [e,Nat.cast_add]; ring
  rw [td_le.mp le_rfl i j (by omega)]
  ring

def dual (p : Bi K) (z : K × K) : K × K :=
  (value z (slopeNum p) / value z (partY p),value z (cutNum p) / value z (partY p))

def chart (p : Bi K) := {z | value z p = 0 ∧ value z (partY p) ≠ 0}

def tangents (p : Bi K) := dual p '' chart p

theorem through_dual {p : Bi K} {z : K × K} (hz : z ∈ chart p) :
    z.2 = (dual p z).1*z.1+(dual p z).2 := by
  have hn := hz.2
  simp only [dual,slopeNum,cutNum,map_neg,map_sub,map_mul,map_add,valcc,valx,valy,hz.1]
  field_simp
  ring

/-- Substitute a rational map given by two numerators and a shared denominator. -/
def numerator (a b c : Bi K) (n : ℕ) (p : Bi K) : Bi K :=
  ∑ i ∈ p.support,∑ j ∈ (p.coeff i).support,
    cc ((p.coeff i).coeff j) * a ^ j * b ^ i * c ^ (n-(i+j))

theorem numerator_degree {a b c : Bi K} {n d : ℕ} (ha : td a ≤ d) (hb : td b ≤ d)
    (hc : td c ≤ d) {p : Bi K} (h : td p ≤ n) : td (numerator a b c n p) ≤ n*d := by
  apply sum_deg
  intro i hi
  apply sum_deg
  intro j hj
  have e := (indices hi hj).trans h
  apply (td_mul_le _ _).trans
  apply le_trans (Nat.add_le_add (td_mul_le _ _) (td_pow_le _ _))
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add (td_mul_le _ _) (td_pow_le _ _)) _)
  rw [ccdeg,zero_add]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (td_pow_le _ _) _) _)
  refine (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left j ha)
    (Nat.mul_le_mul_left i hb)) (Nat.mul_le_mul_left _ hc)).trans ?_
  rw [← Nat.add_mul,← Nat.add_mul,add_comm j i,Nat.add_sub_of_le e]

def tangentNum (p : Bi K) (n : ℕ) (Q : Bi K) :=
  numerator (slopeNum p) (cutNum p) (partY p) n Q

theorem tan_degree {p Q : Bi K} {n : ℕ} (h : td Q ≤ n) :
    td (tangentNum p n Q) ≤ n*(td p-1) :=
  numerator_degree (slope_degree _) (cut_degree _) (pY_deg _) h

theorem eval_num {R : Type*} [CommRing R] (w : Bi K →+* R)
    {a b c : Bi K} {x y : R} (hx : w a = x*w c) (hy : w b = y*w c)
    {p : Bi K} {n : ℕ} (hp : td p ≤ n) :
    w (numerator a b c n p) = applyAt (w.comp (scalar K)) x y p * w c^n := by
  conv_rhs => enter [1];rw [bi_sum p]
  simp only [numerator,map_sum,sum_mul]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  have e := (indices hi hj).trans hp
  simp only [map_mul,map_pow,at_cc,at_x,at_y,hx,hy,RingHom.comp_apply]
  conv_rhs => enter [2];rw [← Nat.add_sub_of_le e,pow_add,pow_add]
  change w (cc _) * _ * _ * _ = w (cc _) * _ * _ * _
  ring

theorem val_num {p : Bi K} {z : K × K} (hz : z ∈ chart p) {Q : Bi K} {n : ℕ}
    (h : td Q ≤ n) :
    value z (tangentNum p n Q) = value (dual p z) Q * value z (partY p)^n := by
  have e : applyAt ((value z).comp (scalar K)) (dual p z).1 (dual p z).2 =
      value (dual p z) := by
    refine hom_ext (fun c => ?_) ?_ ?_ <;> simp [scalar,cc,value,xx,yy,applyAt]
  rw [← e]
  exact eval_num _ (div_mul_cancel₀ _ hz.2).symm (div_mul_cancel₀ _ hz.2).symm h

end Larger

end OddSecants
