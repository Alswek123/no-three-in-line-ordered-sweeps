import WinOK

open Finset
open scoped Classical symmDiff
noncomputable section
namespace Reveal
namespace Bundles
set_option maxHeartbeats 1900000

/-! Multiplication by the indicator (1 + b χ_Y)/2. -/
variable {E V : Type*} [DecidableEq V] {D : ℕ} {A : E → Finset V} {s : E → ℝ}

def hit (Y : Finset V) (b : ℝ) (W : Kernel V) : Kernel V :=
  fun S => (W S + b * W (S ∆ Y)) / 2

theorem hit_product (Y : Finset V) (b : ℝ) (W : Kernel V) (S Z : Finset V) (u v : ℝ)
    (hb : b * b = 1) :
    u*v * hit Y b W (S ∆ Z) =
      (u*b/2) * (v*b/2) * W ((S ∆ Y) ∆ (Z ∆ Y)) +
        (u*b/2) * (v/2) * W ((S ∆ Y) ∆ Z) +
        ((u/2) * (v*b/2) * W (S ∆ (Z ∆ Y)) + (u/2) * (v/2) * W (S ∆ Z)) := by
  have h : (S ∆ Y) ∆ (Z ∆ Y) = S ∆ Z := by
    rw [symmDiff_assoc, symmDiff_left_comm Y Z, symmDiff_self, symmDiff_bot]
  rw [h,symmDiff_right_comm S Y Z, ← symmDiff_assoc S Z Y]
  unfold hit
  linear_combination (-u*v*W (S ∆ Z)/4) * hb

theorem OK.tick {W : Kernel V} (hw : OK A s D W) {Y : Finset V} {b : ℝ}
    (hb : b * b = 1) {d : ℕ} (hD : d+Y.card ≤ D) :
    OK A s d (hit Y b W) := by
  constructor
  · intro I T X c hx
    let F : I × Bool → Finset V := fun z => if z.2 then X z.1 ∆ Y else X z.1
    let g : I × Bool → ℝ := fun z => if z.2 then c z.1*b/2 else c z.1/2
    let P : Finset Bool := {true,false}
    have hF : ∀ z ∈ T ×ˢ P, (F z).card ≤ D := by
      intro z hz
      have he := hx z.1 (mem_product.mp hz).1
      have h' := delta_le (X z.1) Y
      unfold F
      split <;> omega
    apply le_trans (hw.pos _ F g hF)
    apply le_of_eq
    symm
    unfold form
    simp only [sum_product]
    apply sum_congr rfl
    intro i _
    rw [sum_comm (s := P)]
    apply sum_congr rfl
    intro j _
    simp [F,g,P, sum_insert]
    exact hit_product _ _ _ _ _ _ _ hb
  · intro i S h0 h1
    have h2 := delta_le S Y
    have h3 := delta_le (S ∆ A i) Y
    have e : (S ∆ Y) ∆ A i = (S ∆ A i) ∆ Y := symmDiff_right_comm S Y (A i)
    unfold hit
    rw [hw.xor i S (by omega) (by omega), ← e,
      hw.xor i (S ∆ Y) (by omega) (by rw [e]; omega)]
    ring

theorem hit_complement (Y : Finset V) (b : ℝ) (W : Kernel V) (S : Finset V) :
    hit Y b W S + hit Y (-b) W S = W S := by
  unfold hit
  ring

end Bundles
end Reveal
