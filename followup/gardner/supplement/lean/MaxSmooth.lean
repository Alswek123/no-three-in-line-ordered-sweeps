import MaxOrbit

namespace MCap
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime] (ξ ζ : ZMod p) (o : Plane p) (B : Finset (Plane p))

def residue (w : ZMod p × Plane p × Plane p) : Plane p :=
  (arc ξ ζ w.1 + -o) + (-w.2.1 + -w.2.2)

def triples := (nz p ×ˢ (B ×ˢ B)).filter fun w => residue ξ ζ o w = 0

def term (a : Plane p) : ℂ :=
  (hat (nz p) (arc ξ ζ) a * wave a (-o)) * hat B Neg.neg a ^ 2

lemma term_sum :
    ∑ a, term ξ ζ o B a = (p:ℂ)^2 * (triples ξ ζ o B).card := by
  unfold triples
  rw [← hat_sum]
  apply sum_congr rfl
  intro a _
  unfold residue term
  rw [hat_prod (nz p) (fun x => arc ξ ζ x + -o) (B ×ˢ B)
    (fun i => -i.1 + -i.2),hat_prod B Neg.neg B Neg.neg,← sq]
  simp only [hat,wave_add,← sum_mul]

lemma term_zero : term ξ ζ o B 0 = (↑(p-1:ℕ):ℂ) * B.card^2 := by simp [term]

lemma tail_bound (hz : ζ ≠ 0) (large : 1536*p^7 ≤ B.card^4) :
    4*(p:ℝ) * ‖∑ a ∈ univ.erase 0, term ξ ζ o B a‖ ≤ (p:ℝ)^2 * (B.card:ℝ)^2 := by
  have h (a : Plane p) (ha : a ≠ 0) : 4*(p:ℝ) * ‖hat (nz p) (arc ξ ζ) a‖ ≤ B.card := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left (arc_bound ξ hz ha) (by positivity : 0 ≤ (4*(p:ℝ))^4)).trans
    rw [show (4*(p:ℝ))^4*(6*(p:ℝ)^3) = 1536*(p:ℝ)^7 by ring]
    exact_mod_cast large
  calc
    _ ≤ 4*(p:ℝ) * ∑ a ∈ univ.erase 0, ‖term ξ ζ o B a‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (B.card:ℝ) * ∑ a ∈ univ.erase 0, ‖hat B Neg.neg a‖^2 := by
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro a ha
      rw [term,norm_mul,norm_mul,norm_wave,mul_one,norm_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h a (mem_erase.mp ha).1) (sq_nonneg _)
    _ ≤ (B.card:ℝ) * ∑ a, ‖hat B Neg.neg a‖^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
        (fun _ _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by rw [parseval_inj _ _ neg_injective.injOn]; ring

theorem triples_lower (hz : ζ ≠ 0) (large : 1536*p^7 ≤ B.card^4) :
    B.card^2 ≤ 4*p*(triples ξ ζ o B).card := by
  have d := norm_sub_norm_le (term ξ ζ o B 0) (∑ a, term ξ ζ o B a)
  rw [norm_sub_rev,← sum_erase_add _ _ (mem_univ (0:Plane p)),add_sub_cancel_right] at d
  rw [sum_erase_add _ _ (mem_univ (0:Plane p)),term_sum,term_zero,norm_mul,norm_pow,
    norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_natCast,
    Complex.norm_natCast] at d
  have g := (mul_le_mul_of_nonneg_left d (by positivity : 0 ≤ 4*(p:ℝ))).trans
    (tail_bound ξ ζ o B hz large)
  have hp := (Fact.out : p.Prime).two_le
  rw [Nat.cast_sub (by omega),Nat.cast_one] at g
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  suffices (B.card:ℝ)^2 ≤ 4*(p:ℝ)*(triples ξ ζ o B).card by exact_mod_cast this
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)^2 by nlinarith)
  linarith only [g,mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2*(p:ℝ))
    (sub_nonneg.mpr hp')) (sq_nonneg (B.card:ℝ))]

lemma triple_spec {w : ZMod p × Plane p × Plane p} (h : w ∈ triples ξ ζ o B) :
    w.1 ≠ 0 ∧ w.2.1 ∈ B ∧ w.2.2 ∈ B ∧ arc ξ ζ w.1 = o+w.2.1+w.2.2 := by
  simp only [triples,mem_filter,mem_product,mem_nz,residue] at h
  refine ⟨h.1.1,h.1.2.1,h.1.2.2,?_⟩
  rw [← sub_eq_zero]
  exact Eq.trans (by abel) h.2

theorem arc_many (hz : ζ ≠ 0) (large : 1536*p^7 ≤ B.card^4) (T : Finset ℕ)
    (valid : ∀ x : ZMod p, x ≠ 0 → ∀ u ∈ B, ∀ v ∈ B,
      arc ξ ζ x = o+u+v → (ξ+x).val ∈ T) :
    B.card ≤ 4*p*T.card := by
  have bound : (triples ξ ζ o B).card ≤ (T ×ˢ B).card := by
    refine card_le_card_of_injOn (fun w => ((ξ+w.1).val,w.2.1)) ?_ ?_
    · intro w hw
      obtain ⟨hx,hu,hv,e⟩ := triple_spec ξ ζ o B hw
      exact mem_product.mpr ⟨valid _ hx _ hu _ hv e,hu⟩
    · rintro ⟨x,u,v⟩ a ⟨y,r,s⟩ b eq
      have g : (ξ+x).val = (ξ+y).val := (Prod.mk.inj eq).1
      have xeq : x=y := add_left_cancel (ZMod.val_injective p g)
      have ueq : u=r := (Prod.mk.inj eq).2
      subst y r
      have e : o+u+v = o+u+s := (triple_spec ξ ζ o B a).2.2.2.symm.trans
        (triple_spec ξ ζ o B b).2.2.2
      rw [add_left_cancel e]
  rw [card_product] at bound
  by_cases h : B.card = 0
  · rw [h]; exact Nat.zero_le _
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h)
  rw [mul_assoc,← sq]
  exact (triples_lower ξ ζ o B hz large).trans (Nat.mul_le_mul_left _ bound)

end
end MCap
