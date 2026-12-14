import InfoLoss
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
open Finset
noncomputable section
namespace Reveal.Grid

def box (R : ℕ) : Finset (ℕ × ℕ) := Ioc 0 R ×ˢ Ioc 0 R
def radius (k : ℕ) := 4^(k+1)
def block (k : ℕ) := (box (radius k)).filter fun v =>
  v ∉ box (4^k) ∧ v.1.Coprime v.2

def imprimitive (R : ℕ) :=
  (range R).biUnion fun i => (box (R/(i+2))).image
    fun v => (v.1*(i+2),v.2*(i+2))

theorem boxsize (R : ℕ) : (box R).card = R^2 := by
  simp [box,card_product,Nat.card_Ioc,sq]

theorem boxmem {R : ℕ} {v : ℕ × ℕ} :
    v ∈ box R ↔ (0 < v.1 ∧ v.1 ≤ R) ∧ (0 < v.2 ∧ v.2 ≤ R) := by
  simp [box]

theorem cover (k : ℕ) :
    box (radius k) ⊆ block k ∪ (box (4^k) ∪ imprimitive (radius k)) := by
  intro v hv
  by_cases hs : v ∈ box (4^k)
  · exact mem_union_right _ (mem_union_left _ hs)
  by_cases hc : v.1.Coprime v.2
  · exact mem_union_left _ (mem_filter.mpr ⟨hv,hs,hc⟩)
  apply mem_union_right
  apply mem_union_right
  let d := v.1.gcd v.2
  have da : d ∣ v.1 := Nat.gcd_dvd_left _ _
  have db : d ∣ v.2 := Nat.gcd_dvd_right _ _
  obtain ⟨⟨ap,ar⟩,bp,br⟩ := boxmem.mp hv
  have h : 0 < d := Nat.gcd_pos_of_pos_left _ ap
  have hg : d ≠ 1 := fun e => hc (Nat.coprime_iff_gcd_eq_one.mpr e)
  have ha := Nat.le_of_dvd ap da
  have hb := Nat.le_of_dvd bp db
  refine mem_biUnion.mpr ⟨d-2,mem_range.mpr (by omega),?_⟩
  rw [show d-2+2 = d by omega]
  refine mem_image.mpr ⟨(v.1/d,v.2/d), boxmem.mpr ?_, ?_⟩
  · exact ⟨⟨Nat.div_pos ha h, (Nat.le_div_iff_mul_le h).mpr
      ((Nat.div_mul_cancel da).le.trans ar)⟩, Nat.div_pos hb h,
      (Nat.le_div_iff_mul_le h).mpr ((Nat.div_mul_cancel db).le.trans br)⟩
  · exact Prod.ext (Nat.div_mul_cancel da) (Nat.div_mul_cancel db)

theorem reciprocals (k : ℕ) :
    ∑ i ∈ range (k+1), (1:ℝ)/((i:ℝ)+2)^2 ≤ 3/4 - 1/((k:ℝ)+2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ]
    push_cast
    have h : (1:ℝ)/((k:ℝ)+1+2)^2 ≤ 1/((k:ℝ)+2) - 1/((k:ℝ)+1+2) := by
      field_simp
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith

theorem imprimitive_size (R : ℕ) :
    ((imprimitive R).card : ℝ) ≤ (R:ℝ)^2 * (3/4) := by
  have h : (imprimitive R).card ≤ ∑ i ∈ range R, (R/(i+2))^2 := by
    refine card_biUnion_le.trans ?_
    refine sum_le_sum fun i _ => ?_
    exact card_image_le.trans (boxsize _).le
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  rw [Nat.cast_sum] at hc
  have hv : ∑ i ∈ range R, (1:ℝ)/((i:ℝ)+2)^2 ≤ 3/4 := by
    cases R with
    | zero => norm_num
    | succ m => exact (reciprocals m).trans (sub_le_self _ (by positivity))
  refine hc.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hv (sq_nonneg _)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hr : (↑(R/(i+2) : ℕ) : ℝ) * ((i:ℝ)+2) ≤ R := by
    exact_mod_cast Nat.div_mul_le_self R (i+2)
  rw [Nat.cast_pow,mul_one_div,← div_pow]
  exact pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mpr hr) _

theorem block_count (k : ℕ) : (3:ℝ)/16 * (radius k:ℝ)^2 ≤ (block k).card := by
  have h : (radius k)^2 ≤ (block k).card + ((4^k)^2 + (imprimitive (radius k)).card) := by
    rw [← boxsize, ← boxsize]
    exact (card_le_card (cover k)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
  have ha := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at ha
  have hb := imprimitive_size (radius k)
  have hr : (radius k:ℝ) = 4^k * 4 := by simp [radius,pow_succ]
  rw [hr] at ha hb ⊢
  linarith

end Reveal.Grid
