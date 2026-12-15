import TripleExterior

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R : Finset (PG F)}

def linked (p r : PG F) := p ≠ r ∧ ∃ l ∈ emptyLines F, Inc l p ∧ Inc l r
def neighbors (p : PG F) (S : Finset (PG F)) := S.filter (linked p)
def valence (S : Finset (PG F)) (p : PG F) :=
  ∑ l ∈ emptyLines F ∩ linePoints p,multiplicity S l

theorem linked.swap {p r : PG F} (h : linked p r) : linked r p := by
  obtain ⟨ne,l,hl,hp,hr⟩ := h
  exact ⟨ne.symm,l,hl,hr,hp⟩

theorem linked.join {p r : PG F} (h : linked p r) (lp : Inc l p) (lr : Inc l r) :
    l ∈ emptyLines F := by
  obtain ⟨ne,b,hb,hp,hr⟩ := h
  have e := card_le_one.mp (lines_inter ne).le b
    (mem_inter.mpr ⟨mem_line.mpr (inc_swap.mp hp),mem_line.mpr (inc_swap.mp hr)⟩) l
    (mem_inter.mpr ⟨mem_line.mpr (inc_swap.mp lp),mem_line.mpr (inc_swap.mp lr)⟩)
  exact e ▸ hb

theorem neighbor_count (p : PG F) (S : Finset (PG F)) :
    valence S p ≤ (neighbors p S).card + (emptyLines F ∩ linePoints p).card := by
  let L := emptyLines F ∩ linePoints p
  have h (r : PG F) : (L ∩ linePoints r).card ≤
      (if linked p r then 1 else 0) + if p=r then L.card else 0 := by
    by_cases e : p=r
    · rw [if_pos e]
      exact le_trans (card_le_card (inter_subset_left ..)) (Nat.le_add_left ..)
    rw [if_neg e,add_zero]
    by_cases ne : linked p r
    · rw [if_pos ne]
      exact (card_le_card (inter_subset_inter (inter_subset_right ..) (Subset.refl _))).trans
        (lines_inter e).le
    have hz : L ∩ linePoints r = ∅ := by
      apply eq_empty_iff_forall_not_mem.mpr
      intro l hl
      obtain ⟨hx,hr⟩ := mem_inter.mp hl
      obtain ⟨he,hp⟩ := mem_inter.mp hx
      exact ne ⟨e,l,he,inc_swap.mp (mem_line.mp hp),inc_swap.mp (mem_line.mp hr)⟩
    rw [hz,card_empty];exact Nat.zero_le _
  rw [valence,flags_count,neighbors,card_filter]
  apply (sum_le_sum (s:=S) (fun x _ => h x)).trans
  rw [sum_add_distrib,sum_ite_eq]
  split <;> simp [L]

theorem graph_moment (S : Finset (PG F)) :
    (∑ l ∈ emptyLines F,multiplicity S l)^2 ≤
      (emptyLines F).card * ∑ p ∈ S,valence S p := by
  have e := sum_mul_sq_le_sq_mul_sq (emptyLines F) (fun _ => (1:ℕ)) (multiplicity S)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq] at e
  rw [sq]
  simp_rw [valence,← flags]
  exact e

end Larger

end OddSecants
