import DenseCount
import DenseGeo
import DenseHeight
import DenseGcd

namespace Dense
open Finset
noncomputable section

lemma weight_symm (a b : ℕ × ℕ) : weight a b = weight b a := by
  unfold weight height
  rw [Nat.dist_comm a.1 b.1, Nat.dist_comm a.2 b.2]

/-- Lexicographically oriented pairs count each secant once in a cap. -/
theorem energy_unordered (S : Finset (ℕ × ℕ)) :
    energy S = ∑ a ∈ S, ∑ b ∈ S,
      if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) then weight a b else 0 := by
  let f (a b : ℕ × ℕ) := if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) then weight a b else 0
  have h (a b : ℕ × ℕ) : weight a b = f a b + f b a := by
    by_cases e : a = b
    · subst b
      simp [f, weight, height]
    have ne : a.1 ≠ b.1 ∨ a.2 ≠ b.2 := by
      by_contra! hn
      exact e (Prod.ext hn.1 hn.2)
    unfold f
    split_ifs <;> first | omega | simp
    exact weight_symm _ _
  unfold energy
  have total : (∑ a ∈ S, ∑ b ∈ S, weight a b) =
      (∑ a ∈ S, ∑ b ∈ S, f a b) + (∑ a ∈ S, ∑ b ∈ S, f b a) := by
    simp_rw [h, sum_add_distrib]
  rw [total]
  rw [sum_comm (f := fun a b => f b a)]
  change ((∑ a ∈ S, ∑ b ∈ S, f a b) + (∑ a ∈ S, ∑ b ∈ S, f a b)) / 2 =
    ∑ a ∈ S, ∑ b ∈ S, f a b
  ring

variable {P q : ℕ}

theorem vertex_lower (hp : P.Prime) (hq : 0 < q) (h : 4*q < P)
    (a : ℕ × ℕ) (ha : a ∈ pts P q) :
    (R q - 1) / 2 ≤ ∑ b ∈ pts P q, weight a b := by
  obtain ⟨⟨x,t⟩,hm,rfl⟩ := mem_image.mp ha
  obtain ⟨hx,ht⟩ := mem_product.mp hm
  have sub : (Icc 1 q).image (pt P q x) ⊆ pts P q := by
    intro b hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨(x,u),mem_product.mpr ⟨hx,hu⟩,rfl⟩
  have t1 := sum_le_sum_of_subset_of_nonneg (f := weight (pt P q x t)) sub
    (fun _ _ _ => by unfold weight; positivity)
  rw [sum_image (fun _ hu _ hv e => (pt_inj hp hq h hu hv e).2)] at t1
  exact (row_lower P q x t ht).trans t1

theorem energy_lower (hp : P.Prime) (hq : 0 < q) (h : 4*q < P) :
    (pts P q).card * (R q - 1) / 4 ≤ energy (pts P q) := by
  have hb := sum_le_sum (vertex_lower hp hq h)
  rw [sum_const, nsmul_eq_mul] at hb
  unfold energy
  linarith only [hb]

/-- An entirely finite construction, including its normalized secant energy. -/
theorem construction (P q : ℕ) (hp : P.Prime) (hq : 0 < q) (h : 4*q < P) :
    InBoard (P^2 + q^2) (pts P q) ∧ Cap (pts P q) ∧
    (pts P q).card = q * ((P-1)/2-q) ∧
    (pts P q).card * (R q - 1) / 4 ≤ energy (pts P q) :=
  ⟨pts_inBoard hp.pos _, pts_cap hp hq h, pts_card hp hq h, energy_lower hp hq h⟩

end
end Dense
