import WinLines

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! The same separation condition rules out unintended real lifts and
gives a height restriction on the concentrated part of the two-site law. -/
variable {t eps n w : ℝ}

def Separated (t n eps : ℝ) : Prop :=
  ∀ z h : ℤ, z ≠ 0 → |(z:ℝ)| ≤ 2*n → eps ≤ |(h:ℝ)-t*z|

def Near (t n w : ℝ) (a : Lift) :=
  |(a.1:ℝ)| ≤ n ∧ |err t a| ≤ w

theorem abs_prod_le {u v X Y : ℝ} (hu : |u| ≤ X) (hv : |v| ≤ Y) :
    |u*v| ≤ X*Y := by
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) (le_trans (abs_nonneg _) hu)

theorem near_mid {a b c d : Lift} (he : a.1*d.1 = b.1*c.1)
    (ha : Near t n w a) (hb : Near t n w b) (hc : Near t n w c) (hd : Near t n w d) :
    |(mid a b c d:ℝ)| ≤ 4*n*w := by
  have h1 := abs_le.mp (abs_prod_le ha.1 hd.2)
  have h2 := abs_le.mp (abs_prod_le ha.2 hd.1)
  have h3 := abs_le.mp (abs_prod_le hb.1 hc.2)
  have h4 := abs_le.mp (abs_prod_le hb.2 hc.1)
  rw [near_sum t he, neg_mul]
  apply abs_le.mpr
  constructor <;> linarith

theorem near_end {a b c d : Lift} (he : a.1*d.1 = b.1*c.1)
    (ha : Near t n w a) (hb : Near t n w b) (hc : Near t n w c) (hd : Near t n w d) :
    |(endTerm a b c d:ℝ)-t*mid a b c d| ≤ 2*w*w := by
  have h1 := abs_le.mp (abs_prod_le ha.2 hd.2)
  have h2 := abs_le.mp (abs_prod_le hb.2 hc.2)
  rw [← near_product _ he]
  apply abs_le.mpr
  constructor <;> linarith

theorem zero_if_near {z : ℤ} (h : |(z:ℝ)| < 1) : z = 0 := by
  by_contra hn
  have he : (1:ℝ) ≤ |(z:ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hn
  exact not_le_of_gt h he

theorem rotation_rigidity {a b c d : Lift}
    (hs : Separated t n eps) (h0 : eps ≤ 1) (h1 : 2*w*w < eps) (h2 : 4*n*w ≤ 2*n)
    (hn : a.1 ≠ 0) (he : a.1*d.1 = b.1*c.1)
    (ha : Near t n w a) (hb : Near t n w b) (hc : Near t n w c) (hd : Near t n w d) :
    (cross a b = 0 ∧ cross c d = 0) ∨ (cross a c = 0 ∧ cross b d = 0) := by
  have h := lt_of_le_of_lt (near_end he ha hb hc hd) h1
  have hz : mid a b c d = 0 := by
    by_contra hh
    exact not_le_of_gt h (hs _ _ hh ((near_mid he ha hb hc hd).trans h2))
  rw [hz, Int.cast_zero, mul_zero,sub_zero] at h
  exact match_lifts hn he hz (zero_if_near (lt_of_lt_of_le h h0))

theorem same_ratio {a b : Lift} {p q g : ℤ} {H : ℝ}
    (ha : a.1 = g*p) (hb : b.1 = g*q)
    (hu : Near t n w a) (hv : Near t n w b)
    (hp : |(p:ℝ)| ≤ H) (hq : |(q:ℝ)| ≤ H)
    (h : 2*H*w < 1) : p*b.2 = q*a.2 := by
  have e : (p:ℝ)*err t b - (q:ℝ)*err t a = -((p*b.2-q*a.2:ℤ):ℝ) := by
    unfold err
    rw [ha,hb]
    push_cast
    ring
  have h1 := abs_le.mp (abs_prod_le hp hv.2)
  have h2 := abs_le.mp (abs_prod_le hq hu.2)
  apply sub_eq_zero.mp
  apply zero_if_near
  rw [← abs_neg, ← e, abs_lt]
  constructor <;> linarith

end Bundles
end Reveal
