import InfoLoss

open Finset
noncomputable section
namespace Reveal

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A nonempty collection of sets of one size. -/
structure Family (V : Type) where
  sets : Finset (Finset V)
  m : ℕ
  inhabited : sets.Nonempty
  fixed : ∀ T ∈ sets, T.card = m

namespace Family
variable (F : Family V) {A : Finset V} {j : ℕ} {x y : V}

def count (A : Finset V) : ℝ := ((F.sets.filter fun T => A ⊆ T).card : ℝ)
def Valid (A : Finset V) (j : ℕ) : Prop := A.card = j ∧ 0 < F.count A
def hits (A : Finset V) (x : V) : ℝ :=
  if x ∈ A then 0 else F.count (insert x A)
def prob (A : Finset V) (x : V) : ℝ :=
  F.hits A x / (F.count A * ((F.m - A.card : ℕ) : ℝ))

omit [Fintype V] in
theorem nonneg (A : Finset V) : 0 ≤ F.count A := by unfold count; positivity

omit [Fintype V] in
theorem support : 0 < F.count A ↔ ∃ T ∈ F.sets, A ⊆ T := by
  simp only [count, Nat.cast_pos, card_pos, Finset.Nonempty, mem_filter, exists_prop]

omit [Fintype V] in
theorem start : F.Valid ∅ 0 := by
  obtain ⟨T,hT⟩ := F.inhabited
  exact ⟨card_empty, F.support.mpr ⟨T,hT,empty_subset T⟩⟩

omit [Fintype V] in
theorem begin_count : F.count ∅ = (F.sets.card : ℝ) := by simp [count]

omit [Fintype V] in
theorem finish (a : F.Valid A F.m) : F.count A = 1 := by
  obtain ⟨T,hT,h⟩ := F.support.mp a.2
  have hTA := eq_of_subset_of_card_le h ((F.fixed T hT).trans a.1.symm).le
  have he : F.sets.filter (fun U => A ⊆ U) = {A} := by
    ext U
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hU,hu⟩
      exact (eq_of_subset_of_card_le hu ((F.fixed U hU).trans a.1.symm).le).symm
    · rintro rfl
      exact ⟨hTA.symm ▸ hT,Subset.rfl⟩
  simp [count,he]

omit [Fintype V] in
theorem nn (A : Finset V) (x : V) : 0 ≤ F.prob A x := by
  apply div_nonneg _ (mul_nonneg (F.nonneg A) (by positivity))
  unfold hits
  split
  · exact le_rfl
  · exact F.nonneg _

omit [Fintype V] in
theorem zero (hx : x ∈ A) : F.prob A x = 0 := by simp [prob,hits,hx]

omit [Fintype V] in
theorem fresh (hx : 0 < F.prob A x) : x ∉ A := fun h => hx.ne' (F.zero h)

omit [Fintype V] in
theorem valid_insert (a : F.Valid A j) (hx : 0 < F.prob A x) :
    F.Valid (insert x A) (j+1) := by
  have hn := F.fresh hx
  refine ⟨by rw [card_insert_of_not_mem hn,a.1], (F.nonneg _).lt_of_ne ?_⟩
  intro e
  exact hx.ne' (by simp [prob,hits,hn,← e])

theorem hits_sum (A : Finset V) :
    ∑ x, F.hits A x = F.count A * ((F.m - A.card : ℕ) : ℝ) := by
  have ha (x : V) : F.hits A x =
      ∑ T ∈ F.sets.filter (fun T => A ⊆ T), if x ∈ T \ A then (1:ℝ) else 0 := by
    unfold hits count
    rw [sum_boole]
    by_cases hx : x ∈ A
    · simp [hx]
    rw [if_neg hx]
    congr 2
    ext T
    simp only [mem_filter, mem_sdiff, insert_subset_iff, hx]
    tauto
  simp_rw [ha]
  rw [sum_comm]
  calc
    _ = ∑ _T ∈ F.sets.filter (fun T => A ⊆ T), ((F.m - A.card : ℕ) : ℝ) := by
      refine sum_congr rfl fun T hT => ?_
      rw [sum_boole, filter_mem_eq_inter, univ_inter]
      obtain ⟨ht,hs⟩ := mem_filter.mp hT
      have h := card_sdiff_add_card_eq_card hs
      rw [F.fixed T ht] at h
      congr 1
      omega
    _ = _ := by rw [sum_const, nsmul_eq_mul]; rfl

theorem norm (a : F.Valid A j) (hj : j < F.m) : ∑ x, F.prob A x = 1 := by
  simp only [prob, div_eq_mul_inv, ← sum_mul, hits_sum]
  have hcard : 0 < F.m - A.card := by rw [a.1]; omega
  exact mul_inv_cancel₀ (mul_pos a.2 (by exact_mod_cast hcard)).ne'

end Family
end Reveal
