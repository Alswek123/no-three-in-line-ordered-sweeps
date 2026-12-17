import AreaBase
import CyclicEightBound

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

variable {P : I → Point}

/-- If all first coordinates agree modulo m, divide the first
coordinate by m after translating. This removes a factor from each
determinant. -/
theorem Avoid.strip [Fintype I] (a : Avoid (m*n) P) (b : Limit n t)
    (c : ZMod m) (h : ∀ i, ((P i).1 : ZMod m) = c) :
    Fintype.card I ≤ t := by
  let z : ℤ := c.cast
  have hh (i : I) : ∃ w : ℤ, (P i).1 - z = (m:ℤ)*w :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub z (P i).1 m).mp
      ((ZMod.intCast_zmod_cast c).trans (h i).symm)
  choose w hw using hh
  let U := fun i => (w i, (P i).2)
  apply b U
  intro i j k ij ik jk e
  apply a i j k ij ik jk
  apply dvd_trans (show (↑(m*n):ℤ) ∣ m * det (U i) (U j) (U k) by
    rw [Nat.cast_mul];exact mul_dvd_mul_left _ e)
  have eq (i : I) : (P i).1 = (m:ℤ)*w i+z := sub_eq_iff_eq_add.mp (hw i)
  have e1 : det (P i) (P j) (P k) = m * det (U i) (U j) (U k) := by
    simp only [det,U,eq]
    ring
  rw [e1]

theorem Limit.multiply (hm : 0 < m) (b : Limit n t) : Limit (m*n) (m*t) := by
  letI : NeZero m := ⟨hm.ne'⟩
  intro I _ P a
  let f := fun i => ((P i).1 : ZMod m)
  have hx (c : ZMod m) : (fiber f c).card ≤ t := by
    let S := fiber f c
    have r := a.restrict (fun i : S => i.val) Subtype.val_injective
    have d := r.strip b c (fun i => (mem_fiber (f:=f) (i:=i.val)).mp i.property)
    exact (Fintype.card_coe S).symm.le.trans d
  simpa only [ZMod.card] using uniform f hx

theorem descent (hm : 0 < m) (d : n ∣ m) (b : Limit n n) : Limit m m := by
  obtain ⟨r,rfl⟩ := d
  rw [Nat.mul_comm]
  exact Limit.multiply (Nat.pos_of_mul_pos_left hm) b

theorem one : Limit 1 2 := by
  apply reduce_to
  intro I _ P h hc
  obtain ⟨a,_,b,_,c,_,ab,ac,bc⟩ := two_lt_card.mp
    (show 2 < (univ : Finset I).card by rw [card_univ,hc];decide)
  exact h a b c ab ac bc (by simp)

theorem crude (hm : 0 < m) : Limit m (m*2) := by
  have h : Limit (m*1) (m*2) := Limit.multiply hm one
  rw [Nat.mul_one] at h
  exact @h

theorem eight : Limit 8 8 := by
  intro I _ P a
  apply Eight.bound (v:=red 8 P)
  exact fun i j k ij ik jk e => a i j k ij ik jk ((vanishes _ _ _ _ _).mp e)

end LatticeAreas
