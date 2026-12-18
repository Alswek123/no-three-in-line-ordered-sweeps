import MomMixed
namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {Ω V : Type*} {X Y : V → Ω → ℝ} {m β C D b : ℝ} {K : ℕ}
variable {E : (Ω → ℝ) → ℝ} {Z : Ω → ℝ}
variable [DecidableEq V] {v : V} {U : Finset (V × V)} {close : V → V → Prop}

def exceptionCost (U : Finset (V × V)) (close : V → V → Prop)
    (v : V) (m : ℝ) (S : Finset V) :=
  ∑ p ∈ U with ¬regular close v S p,
    (if p.1 ∈ S then 1 else m) * (if p.2 ∈ S then 1 else m)

lemma price_sum (T : Trials X Y m β) (hβ : β ≤ 1) (refl : ∀ i, close i i)
    {S : Finset V} (he : exceptionCost U close v m S ≤ b) :
    (∑ p ∈ U, T.atoms.price S (pair p)) ≤ U.card * m ^ 2 + b := by
  rw [← sum_filter_add_sum_filter_not U (regular close v S)]
  apply add_le_add
  · calc
      _ ≤ ∑ _p ∈ U.filter (regular close v S), m ^ 2 := by
        apply sum_le_sum
        intro p hp
        have h := (mem_filter.mp hp).2.2.2.2
        have h₁ : p.1 ∉ S := fun hp' => (h p.1 hp').1 (refl _)
        have h₂ : p.2 ∉ S := fun hp' => (h p.2 hp').2 (refl _)
        rw [pair_price, if_neg h₁, if_neg h₂, sq]
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (sq_nonneg _)
  · exact le_trans (sum_le_sum fun p _ => pair_price_le T hβ _ p) he

theorem pair_moment (P : Positive E) (hZ : ∀ ω, 0 ≤ Z ω)
    (T : Trials X Y m β) (hβ : β ≤ 1) (hb : 0 ≤ b) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (refl : ∀ i, close i i) (sym : ∀ i j, close i j → close j i)
    (hp : ∀ p ∈ U, p.1 ≠ p.2 ∧ p.1 ≠ v ∧ p.2 ≠ v)
    (joint : ∀ s : Finset (V × Bool), Set.InjOn (Prod.fst : V × Bool → V) ↑s → (∀ j ∈ s, j.1 ≠ v) →
      s.card ≤ K * 2 → E (fun ω => Z ω * ∏ j ∈ s, mixed X Y j ω) ≤ m ^ s.card * C)
    (sharp : ∀ s : Finset (V × Bool), Set.InjOn (Prod.fst : V × Bool → V) ↑s → (∀ j ∈ s, j.1 ≠ v) →
      s.card ≤ K * 2 → separated close v (s.image Prod.fst) →
      E (fun ω => Z ω * ∏ j ∈ s, mixed X Y j ω) ≤ m ^ s.card * D)
    (except : ∀ S : Finset V, S.card ≤ K * 2 → exceptionCost U close v m S ≤ b) :
    E (fun ω => Z ω * (∑ p ∈ U, X p.1 ω * Y p.2 ω) ^ K)
      ≤ estimate (U.card * m ^ 2 + b) b C D K := by
  have e (ω : Ω) : T.atoms.total U pair ω = ∑ p ∈ U, X p.1 ω * Y p.2 ω := by
    simp only [Atoms.total, pair_obs]
  simp_rw [← e]
  apply refined (Good := fun s => separated close v (s.image Prod.fst))
    P hZ (pair_layout T hp) (by positivity) hb hC hD
  · simp [separated]
  · intro s hs hc
    rw [Trials.mass]
    exact joint s hs.distinct hs.allowed hc
  · intro s hs hc hg
    rw [Trials.mass]
    exact sharp s hs.distinct hs.allowed hc hg
  · intro S hS
    exact price_sum T hβ refl (except S hS)
  · intro s _ hc hg
    let S := s.image Prod.fst
    have hsub : (U.filter fun p => ¬separated close v
        ((T.atoms.next s (pair p)).image Prod.fst)) ⊆
        (U.filter fun p => ¬regular close v S p) := by
      intro p hp'
      obtain ⟨hU, hnot⟩ := mem_filter.mp hp'
      exact mem_filter.mpr ⟨hU, fun h => hnot (separated_step sym hg h (pair_next T s p))⟩
    apply le_trans (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => T.atoms.price_nonneg _ _))
    exact le_trans (sum_le_sum fun p _ => pair_price_le T hβ S p)
      (except _ (card_image_le.trans hc))

end
end Heil.Mom
