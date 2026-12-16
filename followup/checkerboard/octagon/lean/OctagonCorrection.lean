import OctagonLayers
import OctagonPrice

namespace CheckSquare
open Board Board.Grid Board.Profile
noncomputable section

variable {m b : ℕ} {z : ℤ} {u : Profile} {r : Root}

lemma counting (b d : ℕ) :
    (∑ i ∈ Finset.range b, if i < d then (1:ℝ) else 0) = (↑(min b d):ℝ) := by
  have h : (Finset.range b).filter (fun i => i < d) = Finset.range (min b d) := by
    ext i
    simp [lt_min_iff]
  rw [←Finset.sum_filter,h]
  simp

theorem inside_cost (h : |z| < (m:ℤ)) (b : ℕ) :
    0 ≤ -correction m b z ∧ -correction m b z ≤ b ∧
      -correction m b z ≤ (m:ℝ)-1-|(z:ℝ)| := by
  let d := ((m:ℤ)-1-|z|).toNat
  have t : -correction m b z = (↑(min b d):ℝ) := by
    unfold correction
    rw [← counting,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have a : |z| < ((m+j+1:ℕ):ℤ) := by omega
    have hz := abs_nonneg z
    have c : |z| < ((m-(j+1):ℕ):ℤ) ↔ j < d := by unfold d; omega
    simp only [cut,c,if_pos a,if_pos h]
    simp
  rw [t]
  refine ⟨by positivity,Nat.cast_le.mpr (min_le_left _ _),?_⟩
  have e : ((min b d:ℕ):ℤ) ≤ (m:ℤ)-1-|z| := by unfold d; omega
  exact_mod_cast e

theorem outside_cost (h : (m:ℤ) ≤ |z|) (b : ℕ) :
    0 ≤ correction m b z ∧ (b:ℝ) - (|(z:ℝ)|-m) ≤ correction m b z := by
  let d := (|z|-(m:ℤ)).toNat
  have t : correction m b z + (↑(min b d):ℝ) = b := by
    unfold correction
    rw [← counting,← Finset.sum_add_distrib]
    calc
      _ = ∑ _i ∈ Finset.range b, (1:ℝ) := by
        apply Finset.sum_congr rfl
        intro j _
        have l : ¬ |z| < ((m-(j+1):ℕ):ℤ) := by omega
        have p : |z| < ((m+j+1:ℕ):ℤ) ↔ ¬ j < d := by unfold d; omega
        simp only [cut,p,if_neg l,if_neg (not_lt.mpr h)]
        split_ifs <;> norm_num
      _ = _ := by simp
  have p : ((min b d:ℕ):ℤ) ≤ |z|-(m:ℤ) := by unfold d; omega
  have q : (↑(min b d):ℝ) ≤ |(z:ℝ)|-m := by exact_mod_cast p
  constructor <;> linarith only [q,t,(Nat.cast_le (α:=ℝ)).mpr (min_le_left b d)]

def steep (x : ℝ) := 1.46-1.26*x

theorem steep_range {x : ℝ} (a : 0 ≤ x) (c : x ≤ 0.4) :
    0.95 ≤ steep x ∧ steep x ≤ 1.46 := by unfold steep; constructor <;> linarith

theorem price_lower (hu : u.Exact r) {x t w : ℝ} (hx : x ≤ 1)
    (ht : 0 ≤ t) (htw : t ≤ w) (hw : w ≤ 0.4) (htx : t ≤ x-u.p) :
    steep w * t ≤ u.priceP x / u.target := by
  have sw := (steep_range (ht.trans htw) hw).1
  have s : steep w * u.target ≤ 1.166-w := by
    have h := mul_le_mul_of_nonneg_left (smallTarget hu)
      (show 0 ≤ steep w by linarith)
    unfold steep at h ⊢
    linarith
  rw [le_div_iff₀ u.posTarget]
  have a : steep w*t*u.target ≤ t*(1.166-w) := by
    linarith only [mul_le_mul_of_nonneg_left s ht]
  apply a.trans
  have b : 1.166 ≤ 2*(u.l-u.p) := by linarith [hu.narrow.1,u.bp.2]
  rcases le_total x u.d with h|h
  · have v : x-u.p ≤ 0.46 := by unfold Profile.d at h; linarith [u.bp.1,u.bh.2]
    have d : 0 ≤ 2*(u.l-u.p)-(x-u.p)-t := by linarith
    have k := (u.push x x).1
    rw [u.lp] at k
    linarith only [k,u.gain_ge (x-u.c),mul_nonneg (sub_nonneg.mpr htx) d,
      mul_le_mul_of_nonneg_left (show 1.166-w ≤ 2*(u.l-u.p)-t by linarith) ht]
  have d1 : 0.33 ≤ u.c-u.p := by unfold Profile.c; linarith [u.bp.2,u.bh.2]
  have d2 : 0.83 ≤ 2*u.l-u.c-u.p := by unfold Profile.c; linarith [hu.narrow.1,u.bp.2,u.bh.1]
  have b0 : 0.273 ≤ u.base := by
    unfold base
    linarith only [mul_le_mul d1 d2 (by norm_num) (by linarith)]
  have lc : 0.34 ≤ u.lineP u.d := by
    have dc : 0.126 ≤ u.d-u.c := by unfold Profile.d Profile.c; linarith [u.bh.1]
    unfold lineP
    linarith only [b0,mul_le_mul (show 0.58 ≤ u.l-u.p by linarith)
      dc (by norm_num) (by linarith)]
  have k := (u.push x x).2
  rw [u.rp] at k
  have q : 0 ≤ (x-u.d)*(2-u.d-x) := mul_nonneg (sub_nonneg.mpr h) (by linarith)
  linarith only [k,u.gain_ge (u.d-x),q,lc,
    mul_le_mul_of_nonneg_left htw ht,
    mul_nonneg (show 0 ≤ 0.4-t by linarith) (show 0 ≤ 0.766-t by linarith)]
end
end CheckSquare
