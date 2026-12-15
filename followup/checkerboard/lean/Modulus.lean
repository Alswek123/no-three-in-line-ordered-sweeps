import AllQuotients
/-! Translation to a square of side n, and to the determinant formulation.
The modulus can be composite. The image is a set and counts a repeated
residue pair only once. -/
namespace Rectangle
open Finset Board Prellberg Prellberg.Conic
noncomputable section

lemma of_no_three {S : Finset Pt} (h : noThree S) : lines S := by
  have aux (L : Pt → ℤ)
      (v : ∀ a b c, L a=L b → L a=L c → det a b c=0) : bounded S L := by
    intro i
    exact_mod_cast intercept h L v i
  refine ⟨aux _ ?_,aux _ ?_,aux _ ?_,aux _ ?_⟩ <;> intro a b c x y
  · simp [Conic.det,← x,← y]
  · simp [Conic.det,← x,← y]
  · unfold plus at x y
    unfold Conic.det
    linear_combination (c.1-a.1)*x - (b.1-a.1)*y
  · unfold minus at x y
    unfold Conic.det
    linear_combination -(c.1-a.1)*x + (b.1-a.1)*y

/-- The more general estimate allows an excess of u residue classes. -/
theorem modular_four (o : Root) {n p : ℕ} (hp : 3 ≤ p) (le : p ≤ n)
    (odd : p%2=1) {e : ℤ} (he : e=0 ∨ e=1) {S : Finset Pt}
    (sub : S ⊆ cells n e) (ok : lines S)
    {u : ℝ} (hu : 0 ≤ u) (lim : ((blocks p S).card:ℝ) ≤ p+u) :
    (S.card:ℝ) ≤ n*alpha o-(p:ℝ)*loss (n/p)+((n/p:ℕ):ℝ)*alpha o*u := by
  have a : n/p*p+n%p=n := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have m : Setup (n/p) p (n%p) e S := by
    refine ⟨?_,Nat.mod_lt _ (by omega),by rwa [a],ok⟩
    exact_mod_cast odd
  have b := m.estimate o (by omega) (Nat.div_pos le (by omega)) he hu lim
  rwa [a] at b

/-- A bound for no-three-in-line subsets of either checkerboard colour.
Requires neither primality nor a no-three hypothesis on the image. -/
theorem modular_gap :
    ∃ z : ℝ, middleRoot z ∧
      ∀ n p : ℕ, 3 ≤ p → p ≤ n → p%2=1 → ∀ e : ℤ, (e=0 ∨ e=1) →
      ∀ S : Finset (ℤ × ℤ), S ⊆ cells n e → noThree S →
      (S.image (fun b => (b.1%(p:ℤ),b.2%(p:ℤ)))).card ≤ p →
      (S.card:ℝ) ≤ n*z - p/(6000*Real.sqrt (2*((n/p:ℕ):ℝ)+2)) := by
  obtain ⟨o⟩ := rootExists
  refine ⟨alpha o,root_order o,?_⟩
  intro n p hp le odd e he S sub ok lim
  have b : (blocks p S).card ≤ p := lim
  have m := modular_four o hp le odd he sub (of_no_three ok) (u:=0) le_rfl
    (by rw [add_zero]; exact_mod_cast b)
  simpa only [loss,mul_zero,add_zero,← mul_div_assoc,mul_one] using m

/-- Quantitative version including supports of cardinality slightly above p. -/
theorem modular_excess :
    ∃ z : ℝ, middleRoot z ∧
      ∀ n p : ℕ, 3 ≤ p → p ≤ n → p%2=1 → ∀ e : ℤ, (e=0 ∨ e=1) →
      ∀ S : Finset (ℤ × ℤ), S ⊆ cells n e → lines S →
      ∀ u : ℝ, 0 ≤ u → ((S.image (fun b => (b.1%(p:ℤ),b.2%(p:ℤ)))).card:ℝ) ≤ p+u →
      (S.card:ℝ) ≤ n*z - p/(6000*Real.sqrt (2*((n/p:ℕ):ℝ)+2)) + ((n/p:ℕ):ℝ)*z*u := by
  obtain ⟨o⟩ := rootExists
  refine ⟨alpha o,root_order o,?_⟩
  intro n p hp le odd e he S sub ok u hu lim
  simpa only [loss,← mul_div_assoc,mul_one] using modular_four o hp le odd he sub ok hu lim

#print axioms modular_four
#print axioms modular_gap
#print axioms modular_excess
end
end Rectangle
