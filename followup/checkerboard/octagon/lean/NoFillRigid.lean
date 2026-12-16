import NoFillSpread

namespace NoFill
open Finset
noncomputable section

theorem distribution_card {J : Finset ℤ} {q : ℤ → ℝ} {w : ℕ} {c d : ℝ}
    (h : Distribution J q w c d) : w ≤ J.card := by
  have t : ∑ j ∈ J, q j ≤ ∑ _ ∈ J, (1:ℝ) := sum_le_sum (fun j hj => (h.cap j hj).2)
  rw [sum_const,nsmul_eq_mul,mul_one,h.total] at t
  exact_mod_cast t

theorem rigid {lo hi : ℝ} {q : ℤ → ℝ} {w : ℕ} {c d : ℝ}
    (h : Distribution (band lo hi) q w c d) (ho : w%2=1)
    (hi0 : lo ≤ hi) (hw : hi-lo < w) :
    spread w c d=0 ∧ ∃ j : ℤ, c=w*(j:ℝ) := by
  have t : (band lo hi).card < w+1 := by
    exact_mod_cast ((band_length hi0).trans_lt (add_lt_add_right hw 1))
  have hwc : (band lo hi).card=w :=
    le_antisymm (Nat.le_of_lt_succ t) (distribution_card h)
  have eq : ∀ i ∈ band lo hi, q i=1 := by
    apply (sum_eq_sum_iff_of_le (s := band lo hi) (g := fun _ => 1) (f := q)
      (fun i hi => (h.cap i hi).2)).mp
    rw [h.total,sum_const,nsmul_eq_mul,mul_one,hwc]
  have E := band_block lo hi
  rw [hwc] at E
  have ec : c=w*midpoint ⌈lo⌉ w := by
    rw [←h.first]
    calc
      _ = ∑ i ∈ band lo hi, ((i:ℝ)+0) := sum_congr rfl fun i hi => by rw [eq i hi,one_mul,add_zero]
      _ = _ := by rw [E,block_lin,add_zero]
  have ed : d=w*((midpoint ⌈lo⌉ w)^2+((w:ℝ)^2-1)/12) := by
    rw [←h.second]
    calc
      _ = ∑ i ∈ band lo hi, ((i:ℝ)+0)^2 := sum_congr rfl fun i hi => by rw [eq i hi,one_mul,add_zero]
      _ = _ := by rw [E,block_sq,add_zero]
  constructor
  · unfold spread
    rw [ec,ed]
    ring
  exact ⟨⌈lo⌉+(w/2:ℕ), by rw [ec,centered ho]⟩

theorem contradiction {lo hi : ℝ} {q : ℤ → ℝ} {b e a k w : ℕ} {z c d : ℝ}
    (hz : Rate z) (f : Frame b e a k w) (h : Distribution (band lo hi) q w c d)
    (len : hi-lo=b-z*b)
    (lower : (e:ℝ)-1 < z*b)
    (first : c=2*(a:ℝ)*b-(a:ℝ)^2+b*e)
    (second : 12*d=(e:ℝ)*(12*(b:ℝ)^2+(e:ℝ)^2-1)+2*b*(4*(b:ℝ)^2-1)-
      2*k*(3*(b:ℝ)^2+(k:ℝ)^2-1)) : False := by
  have ow : w%2=1 := by have := f.odd; have := f.weight; omega
  have le : lo ≤ hi := by
    linarith only [len,mul_le_mul_of_nonneg_left hz.small.le (Nat.cast_nonneg (α := ℝ) b),
      Nat.cast_nonneg (α := ℝ) b]
  apply no_moments hz f (c:=c) (d:=d)
  refine ⟨?_,lower,first,second,variance h (by omega),fun a => rigid h ow le (len.trans_lt a)⟩
  rw [←len]
  exact (Nat.cast_le.mpr (distribution_card h)).trans (band_length le)

end
end NoFill
