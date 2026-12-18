import Grid
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Heil
open Finset
set_option maxHeartbeats 1000000
noncomputable section

/-- Integer offsets with absolute value bounded by H. -/
def offsets (H : ℕ) : Finset ℤ :=
  (range (2*H+1)).image fun t : ℕ => (t : ℤ) - (H : ℤ)

theorem offsets_mem {H : ℕ} {d : ℤ} (h : d.natAbs ≤ H) : d ∈ offsets H := by
  apply mem_image.mpr
  exact ⟨(d + (H:ℤ)).toNat,mem_range.mpr (by omega),by omega⟩

theorem offsets_card (H : ℕ) : (offsets H).card ≤ 2*H+1 :=
  card_image_le.trans (le_of_eq (card_range _))

theorem nonzero_offsets_card (H : ℕ) : ((offsets H).erase 0).card ≤ 2*H := by
  rw [card_erase_of_mem (offsets_mem (by simp))]
  have := offsets_card H
  omega

/-- Separation of integer solutions on the same translate of a lattice line.
    The division argument follows ArcColour.sep in ArcColumn.lean. -/
lemma gcd_separation {a b r s : ℕ} (ha : 0 < a) (e : a*s = b*r) (pr : 0 < r) :
    a / a.gcd b ≤ r := by
  have p := Nat.gcd_pos_of_pos_left b ha
  apply Nat.le_of_dvd pr
  apply (Nat.coprime_div_gcd_div_gcd p).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left p
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), ← mul_assoc,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _), ← e]
  exact Nat.dvd_mul_right _ _

lemma narrow_bucket {r t h : ℕ} (ph : 0 < h) (eq : r/h = t/h) : t-r < h := by
  have z := Nat.lt_mul_div_succ t ph
  rw [←eq,mul_add,mul_one,mul_comm h] at z
  have v := Nat.div_mul_le_self r h
  omega

lemma affine_bucket {a b r t s u : ℕ} (ha : 0 < a)
    (eq : r/(a/a.gcd b) = t/(a/a.gcd b))
    (e : a*gap s u = b*gap r t) : r = t ∧ s = u := by
  have p := Nat.div_gcd_pos_of_pos_left b ha
  have rle := narrow_bucket p eq
  have tle := narrow_bucket p eq.symm
  have rt : r = t := by
    by_contra ne
    have h := gcd_separation ha e (by unfold gap; omega)
    unfold gap at h
    omega
  unfold gap at e
  rw [rt,Nat.sub_self,add_zero,mul_zero] at e
  have h := (mul_eq_zero.mp e).resolve_left ha.ne'
  omega

lemma affine_card {n : ℕ} {α : Type} (S : Finset α) (x y : α → ℕ)
    (hxy : ∀ i j, x i = x j → y i = y j → i = j)
    (xn : ∀ i, x i < n) {a b : ℕ} (ha : 0 < a)
    (e : ∀ i ∈ S, ∀ j ∈ S, a*gap (y i) (y j) = b*gap (x i) (x j)) :
    S.card ≤ (n-1)/(a/a.gcd b) + 1 := by
  rw [←card_range ((n-1)/(a/a.gcd b)+1)]
  apply card_le_card_of_injOn (fun i => x i/(a/a.gcd b))
  · intro i _
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by have := xn i; omega)))
  · intro i hi j hj eq
    exact (affine_bucket ha eq (e i hi j hj)).elim (hxy i j)

end
end Heil

