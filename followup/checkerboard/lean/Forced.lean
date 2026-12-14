import Enclosure
import IntegerGap

/-! A sufficient condition for failure to reach the usual floor. -/
namespace Prellberg
open Board Board.Grid Board.Force

def Forced (z : ℝ) (n : ℕ) : Prop :=
  ∀ e : ℤ, (e=0 ∨ e=1) → ∀ w, feasible n e w → multiples n e 1 w →
    (∑ p ∈ cells n e, w p) < (⌊(n:ℝ)*z⌋ : ℤ)

theorem Forced.integral {z : ℝ} {n : ℕ} (h : Forced z n) {e : ℤ} (he : e=0 ∨ e=1) :
    (Dmono n e:ℤ) < ⌊(n:ℝ)*z⌋ := by
  obtain ⟨S,sub,g,H⟩ := attained n e
  obtain ⟨a,b⟩ := indicator_feasible sub g
  have f := h e he _ a (by
    intro p _
    by_cases t : p ∈ S
    · exact ⟨1,by simp [t]⟩
    exact ⟨0,by simp [t]⟩)
  rw [b,← H] at f
  exact_mod_cast f

variable {n : ℕ} {r : Root} {u : Profile}

theorem force_box (a : u.Exact r) (hn : 1 ≤ n) {X Y Z C : ℝ} {k i : ℤ}
    (p : 0 ≤ n*alpha r-k) (x : n*alpha r-k ≤ X)
    (b : 0 ≤ Y) (y : Y ≤ n*u.gamma-i) (z : n*u.gamma-i ≤ Z)
    (c : 0.79642*X+4/(3*n) ≤ C)
    (g : Good (0.148083*Y-1.96314*X) (0.148084*Z-1.96313*X) C) :
    Forced (alpha r) n := by
  intro e he w hw hm
  have h : (k:ℝ) ≤ ⌊(n:ℝ)*alpha r⌋ := by
    exact_mod_cast Int.le_floor.mpr (show (k:ℝ) ≤ n*alpha r by linarith only [p])
  apply lt_of_lt_of_le _ h
  by_contra! le
  obtain ⟨dl,du,sl,su,_,_,tu⟩ := a.ranges
  let t := u.sep*(n*u.gamma-i)-u.slope*X
  have xp := p.trans x
  have l : 0.148083*Y-1.96314*X ≤ t := sub_le_sub
    (mul_le_mul dl y b u.circle_pos.le) (mul_le_mul_of_nonneg_right su xp)
  have f : t ≤ 0.148084*Z-1.96313*X := sub_le_sub
    (mul_le_mul du z (b.trans y) (by norm_num)) (mul_le_mul_of_nonneg_right sl xp)
  have tc := periodic_estimate a hn he hw hm
  simp only [Nat.cast_one,one_mul] at tc
  have v := a.monotone (show n*alpha r-(∑ p ∈ cells n e, w p) ≤ X by linarith only [le,x]) tc
  rw [u.representative (y:=t) a.bal i (by unfold t; ring) (g.1.trans l)
    (f.trans (g.2.1.trans dl))] at v
  linarith only [fee_above a g l f,v,c,mul_le_mul_of_nonneg_right tu xp]

end Prellberg
