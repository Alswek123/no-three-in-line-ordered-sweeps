import RowDef

namespace RowPacking

set_option maxHeartbeats 2600000
set_option maxRecDepth 6000
open Finset

theorem cross_amount {b d : ℤ} (hd : |d| *1000 ≤ 4*b)
    {f : ℤ} (h : 60*f=b) :
    let r := f + max d 0
    let s := f + max (-d) 0
    r - s = d ∧ b ≤ 60*r ∧ b ≤ 60*s ∧ 1000*r ≤ 21*b ∧ 1000*s ≤ 21*b := by
  have h2 : -d*1000 ≤ 4*b := le_trans (by
    have hh := neg_le_abs d
    omega) hd
  have h3 : d*1000 ≤ 4*b := le_trans (by
    have hh := le_abs_self d
    omega) hd
  dsimp only
  omega

theorem residue_margin {w x a b c : ℤ}
    (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 1000*x ≤ w) (hm : 1000*a ≤ 21*w) (hn : 1000*b ≤ 21*w)
    (hc : 3*(c+x+a+b) = w) :
    28*w ≤ 100*c ∧ 100*c ≤ 34*w := by omega

theorem route {w t a b c d e f : ℤ} (ht : 6*t=w)
    (hl : 28*w ≤ 100*a ∧ 28*w ≤ 100*b ∧ 28*w ≤ 100*c ∧
          28*w ≤ 100*d ∧ 28*w ≤ 100*e ∧ 28*w ≤ 100*f)
    (hu : 100*a ≤ 34*w ∧ 100*b ≤ 34*w ∧ 100*c ≤ 34*w ∧
          100*d ≤ 34*w ∧ 100*e ≤ 34*w ∧ 100*f ≤ 34*w)
    (h : a+b+c=d+e+f) :
    ∃ i j k l m n : ℤ, i+j=a ∧ k+l=b ∧ m+n=c ∧
       k+m=d ∧ i+n=e ∧ j+l=f ∧ 20*i ≥ w ∧ 20*j ≥ w ∧ 20*k ≥ w ∧
       20*l ≥ w ∧ 20*m ≥ w ∧ 20*n ≥ w := by
  exact ⟨t, a-t, d-c+e-t, f-a+t, c-e+t, e-t, by omega⟩

theorem offset {a c x y b : ℤ}
    (h : c-a ≤ 1) (hw : 0 ≤ b)
    (hx : a*b ≤ x) (hx' : x < (c+1)*b)
    (hy : a*b ≤ y) (hy' : y < (c+1)*b) (hr : x%3 ≠ y%3) :
    |y-x| ≤ 2*b ∧ (y-x)%3 ≠ 0 := by
  have hd : (c+1)*b ≤ a*b+2*b := by
    nlinarith [mul_le_mul_of_nonneg_right h hw]
  rw [abs_le]
  omega

theorem even_and_odd (i j a : ℤ) :
    (2*j+a) - (2*i+a) = 2*(j-i) ∧ (2*i+a+(2*j+a))%2=0 := by omega

end RowPacking
