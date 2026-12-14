import Quantized
open Board Board.Short
namespace Prellberg

theorem exceptional {n k : ℕ} {e : ℤ} {w : ℤ × ℤ → ℝ} {r : Root}
    (hn : 1 ≤ n) (he : e=0 ∨ e=1) (hw : feasible n e w) (hm : multiples n e 1 w)
    (mass : (∑ p ∈ cells n e, w p) = k)
    (bad : n*alpha r - k ≤ 1/(3000*Real.sqrt n)) :
    marked n k := by
  obtain ⟨u,a⟩ := profileExists r
  have np : 0 < (n:ℝ) := by positivity
  have sp : 0 < Real.sqrt n := by positivity
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have limit : n ≤ 4294967296 := by
    have gap := integer_separation a hn he hw hm
    rw [mass] at gap
    have edge : 1/(2700*Real.sqrt n) < 1/(3000*Real.sqrt n)+2*(1/(n:ℝ)) :=
      gap.trans_le (add_le_add bad le_rfl)
    have eq : (n:ℝ) = Real.sqrt n ^ 2 := sq.symm
    have b : Real.sqrt n < 54000 := by
      rw [show 1/(2700*Real.sqrt n)=(Real.sqrt n/2700)*(1/n) by
            field_simp; linarith only [sq],
          show 1/(3000*Real.sqrt n)=(Real.sqrt n/3000)*(1/n) by
            field_simp; linarith only [sq],← add_mul] at edge
      have z := lt_of_mul_lt_mul_right edge (by positivity)
      linarith only [z]
    have c : (n:ℝ) ≤ 4294967296 := by
      linarith only [pow_le_pow_left₀ sp.le b.le 2,eq]
    exact_mod_cast c
  obtain ⟨v,⟨window,pass⟩,lo,hi⟩ := locate
    (show (1:ℤ) ≤ n by omega) (by omega)
  obtain ⟨j,dl,_,er⟩ := simultaneous a hn he hw hm
  rw [mass] at dl er
  simp only [Nat.cast_one,one_mul] at er
  exact v.sound window pass (real_test a hn dl bad er v window lo hi)

end Prellberg
