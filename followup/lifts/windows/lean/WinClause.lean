import WinHit

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Eliminate one forbidden triple from the parity equation. -/
variable {E V : Type*} [DecidableEq V] {D : ℕ} {A : E → Finset V} {s : E → ℝ}

variable {X Y Z : Finset V} {a b c : ℝ} {W : Kernel V}

def line (X Y Z : Finset V) (a b c : ℝ) (W : Kernel V) : Kernel V :=
  fun T => 2 * W T - hit X a W T - hit Y b W T - hit Z c W T

theorem OK.relation (hw : OK A s D W) (i : E) (he : A i = X ∆ Y ∆ Z)
    (hs : s i = -(a*b*c)) (ha : a*a=1) (hb : b*b=1) (hc : c*c=1)
    (S : Finset V) (hd : S.card + X.card + Y.card + Z.card ≤ 2*D) :
    a*b*c*W (S ∆ X ∆ Y ∆ Z) = -W S := by
  have h1 := delta_le S X
  have h2 := delta_le (S ∆ X) Y
  have h3 := delta_le (S ∆ X ∆ Y) Z
  have h4 : S ∆ A i = S ∆ X ∆ Y ∆ Z := by simp only [he,symmDiff_assoc]
  rw [← h4, hw.xor i S (by omega) (by rw [h4]; omega), hs]
  have h5 : a*b*c*(a*b*c) = 1 := by
    rw [show a*b*c*(a*b*c) = a*a*(b*b)*(c*c) by ring,ha,hb,hc]
    norm_num
  linear_combination -W S * h5

theorem OK.pair (hw : OK A s D W) (i : E) (he : A i = X ∆ Y ∆ Z)
    (hs : s i = -(a*b*c)) (ha : a*a=1) (hb : b*b=1)
    (S : Finset V) (hd : S.card + X.card + Y.card + Z.card ≤ 2*D) :
    a*b*W (S ∆ X ∆ Y) = -c*W (S ∆ Z) := by
  have h1 := delta_le S X
  have h2 := delta_le (S ∆ X) Y
  have h3 := delta_le S Z
  have h4 : S ∆ Z ∆ A i = S ∆ X ∆ Y := by
    rw [he,symmDiff_assoc S Z, symmDiff_left_comm Z, symmDiff_self,symmDiff_bot,
        ← symmDiff_assoc]
  rw [← h4, hw.xor i (S ∆ Z) (by omega) (by rw [h4]; omega), hs]
  have h5 : a*b*(a*b) = 1 := by
    rw [show a*b*(a*b) = a*a*(b*b) by ring,ha,hb]
    norm_num
  linear_combination (-c*W (S ∆ Z)) * h5

theorem OK.identities (hw : OK A s D W) (i : E) (he : A i = X ∆ Y ∆ Z)
    (hs : s i = -(a*b*c)) (ha : a*a=1) (hb : b*b=1) (hc : c*c=1)
    (S : Finset V) (hd : S.card + X.card + Y.card + Z.card ≤ 2*D) :
    hit X a (hit Y b (hit Z c W)) S = 0 ∧
    line X Y Z a b c W S = 2 * hit X (-a) (hit Y (-b) (hit Z (-c) W)) S := by
  have t := hw.relation i he hs ha hb hc S hd
  have p := hw.pair i he hs ha hb S hd
  have q := hw.pair (a:=a) (b:=c) (c:=b) (X:=X) (Y:=Z) (Z:=Y)
    i (by rw [he,symmDiff_right_comm]) (by rw [hs]; ring) ha hc S (by omega)
  have r := hw.pair (a:=b) (b:=c) (c:=a) (X:=Y) (Y:=Z) (Z:=X)
    i (by rw [he,symmDiff_assoc,symmDiff_comm X]) (by rw [hs]; ring) hb hc S (by omega)
  unfold line hit
  constructor
  · linear_combination (1/8)*t + (1/8)*p + (1/8)*q + (1/8)*r
  · linear_combination (1/4)*t - (1/4)*p - (1/4)*q - (1/4)*r

theorem OK.capacity (hw : OK A s D W) (i : E) (he : A i = X ∆ Y ∆ Z)
    (hs : s i = -(a*b*c)) (ha : a*a=1) (hb : b*b=1) (hc : c*c=1)
    {d : ℕ} (hd : d + X.card + Y.card + Z.card ≤ D) :
    OK A s d (line X Y Z a b c W) := by
  have hz := hw.tick (b := -c) (Y := Z) (by rw [neg_mul_neg,hc]) hd
  have hy := hz.tick (b := -b) (Y := Y) (by rw [neg_mul_neg,hb]) (le_refl _)
  have hx := hy.tick (b := -a) (Y := X) (by rw [neg_mul_neg,ha]) (le_refl _)
  apply (hx.scale (r:=2) (by norm_num)).eq_on
  intro T ht
  exact (hw.identities i he hs ha hb hc T (by omega)).2.symm

end Bundles
end Reveal
