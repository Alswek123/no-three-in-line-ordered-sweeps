import GridPointCount
import GridScale

/-! ## Final -/

namespace Fifths
open Finset Real Jet
noncomputable section

lemma unconditional_threshold (B : ℕ) (bp : 10 ≤ B) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ R : ℕ, N ≤ R^B → R ≤ N →
      ∃ m : ℕ, 8 ≤ m ∧ Window N m ∧
        Conditions N R (base m^loss 2 B) (base m^3*R^2) (2*B) ∧
        PointCount N R (base m^3*R^2) (2*B) := by
  obtain ⟨t,ht⟩ := uniform_sufficient (2*B)
  let b := 8 + t + (2*B) + budgetD (2*B) + (range (2*B+1)).sup Curve.width + pointThreshold B
  let L := (2*B+2) + (Curve.width (2*B)).factorial
  refine ⟨base b^b + L^B + 1,fun N n R u rn => ?_⟩
  have i : 8 ≤ b := by unfold b; omega
  obtain ⟨m,p,w⟩ := windows (by omega : 1 ≤ b) (by omega : base b^b ≤ N)
  have k : 8 ≤ m := i.trans p
  have g : L < R := by
    by_contra! e
    have := u.trans (Nat.pow_le_pow_left e B)
    omega
  have r : (2*B+2) ≤ R := by unfold L at g; omega
  obtain ⟨s,v⟩ := w.lower (by omega)
  have j : (2*B) ≤ R^2 := le_trans (by omega : (2*B) ≤ R) (Nat.le_self_pow (by decide) _)
  have o : ∀ d ≤ (2*B), Curve.width d ≤ N := by
    intro d hd
    have e := le_sup (s:=range (2*B+1)) (f:=Curve.width) (mem_range.mpr (Nat.lt_succ_of_le hd))
    unfold b at p
    omega
  have v' := (log_le_log (Nat.cast_pos.mpr (show 0 < R by omega)) (Nat.cast_le.mpr rn)).trans
    (log_base_le k (by omega) w.2)
  refine ⟨m,k,w,scale_ready (by omega) (by unfold b at p; omega) (by omega) w.2
    (by omega) j o (ht _ (by unfold b at p; omega)) 2,?_⟩
  exact point_count bp (by omega) (by omega) u (o (2*B) le_rfl) (by unfold L at g; omega)
    v' (by unfold b at p; omega)

lemma radius_le {N R k : ℕ} (n : 4 ≤ N) (h : k ≤ N^2) (b : R^4 ≤ 16*k) : R ≤ N := by
  have e : R^4 ≤ N^4 := by
    apply b.trans
    rw [show 4 = 2+2 from rfl,pow_add]
    exact Nat.mul_le_mul (by nlinarith) h
  exact le_of_not_gt fun v => e.not_lt (Nat.pow_lt_pow_left v (by decide))

theorem grid_power :
    ∃ K : ℕ, ∀ N ≥ K, ∀ S : Finset Site, MaxCap N S →
      ∃ m : ℕ, 8 ≤ m ∧ Window N m ∧ N^4 ≤ base m^(gridExp 2) * S.card^5 := by
  obtain ⟨k,f⟩ := unconditional_threshold 10 le_rfl
  refine ⟨k+4,fun N n S a => ?_⟩
  have l : 0 < S.card := by
    have v := coarse a (by omega)
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z] at v
    omega
  obtain ⟨R,b,t⟩ := fourth l
  have y : S.card ≤ N^2 := (card_le_card a.1).trans_eq (card_board N)
  obtain ⟨m,p,w,sc,pc⟩ := f N (by omega) R (coarse_power (by omega) a b)
    (radius_le (by omega) y t)
  have z := grid_absorb (A:=2) b a p w sc pc
  refine ⟨m,p,w,(Nat.pow_le_pow_left z 4).trans ?_⟩
  have g := Nat.pow_le_pow_left t 5
  have j : 16^5 ≤ base m^20 := le_trans (by decide : 16^5 ≤ 2^20)
    (Nat.pow_le_pow_left (base_two m) _)
  rw [mul_pow,show (R^5)^4 = (R^4)^5 by ring]
  rw [mul_pow] at g
  apply (Nat.mul_le_mul_left _ (g.trans (Nat.mul_le_mul_right _ j))).trans
  rw [gridExp]
  exact le_of_eq (by ring)

theorem lattice_four_fifths :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ N ≥ K, ∀ S : Finset Site, MaxCap N S →
      (N:ℝ)^((4:ℝ)/5) * exp (-C * (log N / log (log N))) ≤ S.card := by
  obtain ⟨j,b⟩ := grid_power
  refine ⟨4*(gridExp 2:ℝ)/5,by unfold gridExp; positivity,j,fun N n S s => ?_⟩
  obtain ⟨m,p,w,e⟩ := b N n S s
  exact to_rate p w e

theorem gardner :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, ∀ N ≥ K,
      (N:ℝ)^((4:ℝ)/5) * exp (-C * (log N / log (log N))) ≤ minMax N := by
  obtain ⟨C,p,k,h⟩ := lattice_four_fifths
  refine ⟨C,p,k,fun N n => ?_⟩
  obtain ⟨S,a,b⟩ := minMax_attained N
  rw [← b]
  exact h N n S a

end
end Fifths
