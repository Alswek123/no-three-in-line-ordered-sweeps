import DenseBase
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card

namespace Dense
open Finset
variable {P q : ℕ}

lemma residue_inj (hp : P.Prime) (hq : 0 < q) (h : 4*q < P)
    {x y : ℕ} (hx : x < P) (hy : y < P) (e : q*x%P = q*y%P) : x = y := by
  have co : P.Coprime q :=
    hp.coprime_iff_not_dvd.mpr (fun d => not_le_of_gt (by omega : q < P) (Nat.le_of_dvd hq d))
  exact (Nat.ModEq.cancel_left_of_coprime co (show q*x ≡ q*y [MOD P] from e)).eq_of_lt_of_lt hx hy

theorem xs_card (hp : P.Prime) (hq : 0 < q) (h : 4*q < P) :
    (xs P q).card = (P-1)/2 - q := by
  have perm : (range P).image (fun x => q*x%P) = range P := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ hp.pos)
    · rw [card_image_of_injOn]
      exact fun x hx y hy => residue_inj hp hq h (mem_range.mp hx) (mem_range.mp hy)
  have e : (xs P q).card = (Icc (q+1) ((P-1)/2)).card := by
    refine card_bij (fun x _ => q*x%P) ?_ ?_ ?_
    · exact fun x hx => mem_Icc.mpr (mem_filter.mp hx).2
    · exact fun x hx y hy => residue_inj hp hq h (mem_range.mp (mem_filter.mp hx).1)
        (mem_range.mp (mem_filter.mp hy).1)
    · intro y hy
      have b := mem_Icc.mp hy
      have ym : y ∈ range P := mem_range.mpr (by omega)
      rw [← perm] at ym
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ym
      exact ⟨x,mem_filter.mpr ⟨hx,b⟩,rfl⟩
  rw [e, Nat.card_Icc]
  omega

theorem pt_inj (hp : P.Prime) (hq : 0 < q) (h : 4*q < P)
    {x y t u : ℕ} (ht : t ∈ Icc 1 q) (hu : u ∈ Icc 1 q)
    (e : pt P q x t = pt P q y u) : x = y ∧ t = u := by
  have he : P*x+q*t = P*y+q*u := congrArg Prod.fst e
  have hm := congrArg (fun a => a % P) he
  dsimp only at hm
  rw [Nat.mul_add_mod, Nat.mul_add_mod] at hm
  have et := residue_inj hp hq h (lt_of_le_of_lt (mem_Icc.mp ht).2 (by omega : q < P))
    (lt_of_le_of_lt (mem_Icc.mp hu).2 (by omega : q < P)) hm
  subst u
  exact ⟨Nat.eq_of_mul_eq_mul_left hp.pos (Nat.add_right_cancel he),rfl⟩

theorem pts_card (hp : P.Prime) (hq : 0 < q) (h : 4*q < P) :
    (pts P q).card = q * ((P-1)/2 - q) := by
  unfold pts
  rw [card_image_of_injOn, card_product, xs_card hp hq h, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]
  intro i hi j hj e
  obtain ⟨h₁,h₂⟩ := pt_inj hp hq h (mem_product.mp hi).2 (mem_product.mp hj).2 e
  exact Prod.ext h₁ h₂

theorem pts_inBoard (hp : 0 < P) (q : ℕ) :
    InBoard (P^2 + q^2) (pts P q) := by
  intro a ha
  obtain ⟨⟨x,t⟩,hm,rfl⟩ := mem_image.mp ha
  have hx : x < P := mem_range.mp (mem_filter.mp (mem_product.mp hm).1).1
  have ht : t ≤ q := (mem_Icc.mp (mem_product.mp hm).2).2
  have hz : x^2%P < P := Nat.mod_lt _ hp
  have xa : P*x < P^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hx hp
  have ya : P*(x^2%P) < P^2 := by rw [sq P]; exact Nat.mul_lt_mul_of_pos_left hz hp
  have xb : q*t ≤ q^2 := by rw [sq]; exact Nat.mul_le_mul_left q ht
  exact ⟨Nat.add_lt_add_of_lt_of_le xa xb,
    Nat.add_lt_add_of_lt_of_le ya (Nat.pow_le_pow_left ht 2)⟩

theorem size_bounds (hp : P.Prime) (hq : 0 < q) (h : 4*q < P) (h' : P ≤ 8*q) :
    q^2 ≤ (pts P q).card ∧ (pts P q).card ≤ P^2 + q^2 ∧ P^2 + q^2 ≤ 65*(pts P q).card := by
  have lo : q^2 ≤ (pts P q).card := by
    rw [pts_card hp hq h, sq]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨lo, ?_, ?_⟩
  · rw [pts_card hp hq h]
    exact le_trans (Nat.mul_le_mul (by omega : q ≤ P) (by omega : (P-1)/2-q ≤ P))
      (by rw [← sq]; omega)
  · have := Nat.pow_le_pow_left h' 2
    nlinarith

end Dense
