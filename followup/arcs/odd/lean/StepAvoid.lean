import StepDistance

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger.Inverse
open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R S : Finset (PG F)}

def heavy (R : Finset (PG F)) := univ.filter (fun l => 2 ≤ multiplicity R l)

def used (R : Finset (PG F)) :=
  (oddSecants (conic F)).filter (fun l => 1 ≤ multiplicity R l)

theorem heavy_count (R : Finset (PG F)) :
    2*(heavy R).card + R.card ≤ R.card^2 := by
  have b : 2*(heavy R).card + ∑ l,multiplicity R l ≤ ∑ l,(multiplicity R l)^2 := by
    rw [heavy,card_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro l _
    split
    · nlinarith
    rename_i h
    have a : multiplicity R l = 0 ∨ multiplicity R l = 1 := by omega
    rcases a with h|h <;> rw [h] <;> decide
  rw [first_moment,second_moment] at b
  nlinarith

theorem used_count (ht : (2:F) ≠ 0) (R : Finset (PG F)) :
    (used R).card ≤ 2*R.card := by
  have b : (used R).card ≤ ∑ l ∈ oddSecants (conic F),multiplicity R l := by
    rw [used,card_filter]
    apply sum_le_sum
    intro l _
    split <;> omega
  have c := (flag_upper ht R).1
  omega

theorem avoid (ht : (2:F) ≠ 0) (R : Finset (PG F))
    (hb : R.card*(R.card+4) ≤ Fintype.card F) :
    ∃ p ∈ conic F,p ∉ R ∧ ∀ l, Inc l p →
      multiplicity R l ≤ 1 ∧ (l ∈ oddSecants (conic F) → multiplicity R l = 0) := by
  let L := heavy R ∪ used R
  have h : ∑ p ∈ conic F, (L ∩ linePoints p).card ≤ 2*L.card := by
    rw [← flags_count]
    refine le_trans (b:=∑ _ ∈ L,(2:ℕ)) (sum_le_sum fun l _ => arc_conic ht l) ?_
    simp [mul_comm]
  have b : 2*L.card + R.card ≤ Fintype.card F := by
    have z : L.card ≤ (heavy R).card+(used R).card := card_union_le ..
    nlinarith [used_count ht R,heavy_count R]
  by_contra! non
  have e : (conic F \ R).card ≤ ∑ p ∈ conic F, (L ∩ linePoints p).card := by
    rw [show conic F \ R = (conic F).filter (fun p => p ∉ R) by ext;simp,card_filter]
    apply sum_le_sum
    intro p hp
    split
    · rename_i hn
      obtain ⟨l,hl,he⟩ := non p hp hn
      apply card_pos.mpr
      refine ⟨l,mem_inter.mpr ⟨?_,mem_line.mpr (inc_swap.mp hl)⟩⟩
      by_cases t : multiplicity R l ≤ 1
      · specialize he t
        apply mem_union_right
        exact mem_filter.mpr ⟨he.1,by have := he.2;omega⟩
      apply mem_union_left
      exact mem_filter.mpr ⟨mem_univ _,by omega⟩
    exact Nat.zero_le _
  have t : (conic F).card ≤ (conic F \ R).card+R.card := card_le_card_sdiff_add_card
  rw [conic_size] at t
  omega

end Larger.Inverse

end OddSecants
