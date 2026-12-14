import Field
import Mathlib.Data.ZMod.Basic

/-! Removing the index factor in the cubic norm, then descending modulo 5. -/
namespace Board.Cubic
noncomputable section

def form {A : Type} [CommRing A] (n k j : A) : A :=
  19*j^3-61*j^2*k+88*j^2*n-315*j*k^2+1056*j*k*n-960*j*n^2+
  633*k^3-3864*k^2*n+7488*k*n^2-4608*n^3

theorem inert : ∀ n k j : ZMod 5, form n k j = 0 → n=0 ∧ k=0 ∧ j=0 := by
  decide +kernel

theorem descend (n k j : ℤ) (h : form n k j = 0) : n=0 := by
  induction hn : n.natAbs using Nat.strong_induction_on generalizing n k j with
  | h d ih =>
    have z : form (n:ZMod 5) (k:ZMod 5) (j:ZMod 5) = 0 := by
      have hz := congrArg (fun x : ℤ => (x:ZMod 5)) h
      dsimp only [form] at hz ⊢
      push_cast at hz
      exact hz
    obtain ⟨h1,h2,h3⟩ := inert _ _ _ z
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1 h2 h3
    obtain ⟨a,rfl⟩ := h1
    obtain ⟨b,rfl⟩ := h2
    obtain ⟨c,rfl⟩ := h3
    norm_num at hn h ⊢
    by_contra ne
    have eq : form a b c = 0 := by
      have m : 125 * form a b c = 0 := by
        unfold form at h ⊢
        linear_combination h
      exact (mul_eq_zero.mp m).resolve_left (by decide)
    have a0 := ih a.natAbs (by omega) a b c eq rfl
    omega

theorem nonzero {n : ℕ} (hn : 1 ≤ n) (k j : ℕ) :
    1 ≤ |form (n:ℝ) k j| := by
  have h : form (n:ℤ) k j ≠ 0 := fun h => (by omega : (n:ℤ) ≠ 0) (descend _ _ _ h)
  have t : (1:ℤ) ≤ |form (n:ℤ) k j| := by have := abs_pos.mpr h; omega
  unfold form at t ⊢
  exact_mod_cast t

end
end Board.Cubic
