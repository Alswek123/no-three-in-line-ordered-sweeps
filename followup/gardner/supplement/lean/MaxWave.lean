import MaxLabels
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Data.Fintype.BigOperators

namespace MCap
open Finset
open scoped ComplexConjugate Real
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev Plane (p : ℕ) := ZMod p × ZMod p

def charExp (x : ZMod p) : ℂ :=
  Complex.exp (x.val * (2 * π * Complex.I) / p)

omit [Fact p.Prime] in
@[simp] lemma charExp_zero : charExp (0 : ZMod p) = 1 := by simp [charExp]

lemma charExp_add (x y : ZMod p) : charExp (x+y) = charExp x * charExp y := by
  unfold charExp
  rw [← Complex.exp_add,← add_div,← add_mul,← Nat.cast_add]
  rcases lt_or_ge (x.val+y.val) p with h|h
  · rw [ZMod.val_add_of_lt h]
  · have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [ZMod.val_add_val_of_le h,Nat.cast_add,add_mul,add_div,mul_div_cancel_left₀ _ hp,
      Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

lemma charExp_one : charExp (1 : ZMod p) ≠ 1 := by
  have hp := (Fact.out : p.Prime).one_lt
  have pp : (p:ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have pi : (2 * π * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  unfold charExp
  rw [ZMod.val_one'' (by omega), Nat.cast_one,one_mul]
  intro h
  obtain ⟨u,e⟩ := Complex.exp_eq_one_iff.mp h
  rw [div_eq_iff pp,mul_right_comm (u:ℂ)] at e
  have a : (1:ℂ) = u * (p:ℂ) := mul_right_cancel₀ pi (by rwa [one_mul])
  have b : (1:ℤ) = u * p := by exact_mod_cast a
  rcases le_or_gt u 0 with t|t
  · nlinarith
  · have : 1 ≤ u := t
    nlinarith

@[simp] lemma norm_charExp (x : ZMod p) : ‖charExp x‖ = 1 := by
  unfold charExp
  rw [Complex.norm_exp]
  simp only [Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
    Complex.natCast_im,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  simp

lemma charExp_neg (x : ZMod p) : charExp (-x) = conj (charExp x) := by
  have h : charExp x ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_charExp]; norm_num)
  apply mul_left_cancel₀ h
  rw [← charExp_add,add_neg_cancel,charExp_zero,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,norm_charExp]
  simp

def wave (a x : Plane p) : ℂ := charExp (a.1*x.1+a.2*x.2)

@[simp] lemma wave_zero (x : Plane p) : wave 0 x = 1 := by simp [wave]
@[simp] lemma wave_at_zero (a : Plane p) : wave a 0 = 1 := by simp [wave]
@[simp] lemma norm_wave (a x : Plane p) : ‖wave a x‖ = 1 := norm_charExp _

lemma wave_more (a b x : Plane p) : wave (a+b) x = wave a x * wave b x := by
  simp only [wave,Prod.fst_add,Prod.snd_add,← charExp_add]
  congr 1
  ring

lemma wave_add (a x y : Plane p) : wave a (x+y) = wave a x * wave a y := by
  simp only [wave,Prod.fst_add,Prod.snd_add,← charExp_add]
  congr 1
  ring

lemma wave_neg (a x : Plane p) : wave a (-x) = conj (wave a x) := by
  simp only [wave,Prod.fst_neg,Prod.snd_neg,mul_neg,← neg_add, charExp_neg]

lemma orth (x : Plane p) : (∑ a : Plane p, wave a x) = if x=0 then (p:ℂ)^2 else 0 := by
  split
  · next hx => simp [hx,Plane,Fintype.card_prod,ZMod.card,sq]
  · next hx =>
    obtain ⟨b,hb⟩ : ∃ b : Plane p, wave b x ≠ 1 := by
      by_cases t : x.1 = 0
      · have u : x.2 ≠ 0 := fun e => hx (Prod.ext t e)
        exact ⟨(0,x.2⁻¹),by simpa [wave,inv_mul_cancel₀ u] using (charExp_one (p:=p))⟩
      · exact ⟨(x.1⁻¹,0),by simpa [wave,inv_mul_cancel₀ t] using (charExp_one (p:=p))⟩
    have h := Equiv.sum_comp (Equiv.addRight b) (fun a => wave a x)
    simp only [Equiv.coe_addRight,wave_more,← sum_mul] at h
    by_contra ha
    exact hb (mul_left_cancel₀ ha (by rwa [mul_one]))

end
end MCap
