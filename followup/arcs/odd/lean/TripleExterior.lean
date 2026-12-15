import TripleConic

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

theorem ext_pencil (ht : (2:F) ≠ 0) (hp : p ∈ exterior F) :
    p ∉ conic F ∧ 2*(emptyLines F ∩ linePoints p).card = Fintype.card F-1 := by
  have e : (linePoints p).filter (fun l => multiplicity (conic F) l = 0) =
      emptyLines F ∩ linePoints p := by ext;simp [emptyLines,and_comm]
  have h := arc_tallies (arc_conic ht) (linePoints p)
  rw [pinned,e,inter_comm _ (oddSecants _),ext_mem.mp hp,conic_size,line_card] at h
  have n : p ∉ conic F := by
    intro he
    rw [if_pos he] at h
    omega
  rw [if_neg n] at h
  exact ⟨n,by omega⟩

theorem empty_cap (ht : (2:F) ≠ 0) (hl : l ∈ emptyLines F) :
    2*(exterior F ∩ linePoints l).card ≤ Fintype.card F+1 := by
  let T := oddSecants (conic F)
  have n : l ∉ T := by
    have := (mem_filter.mp hl).2
    simp [T,oddSecants,this]
  have h := pinned T l
  rw [if_neg n,add_zero,show T.card = _ from odd_conic_card ht] at h
  have e : exterior F ∩ linePoints l =
      (linePoints l).filter (fun p => multiplicity T p = 2) := by
    ext;simp [exterior,T,and_comm]
  rw [e,card_filter,mul_sum,← h]
  apply sum_le_sum
  intro p _
  split <;> omega

theorem empty_mem : l ∈ emptyLines F ↔ multiplicity (conic F) l = 0 := by
  simp [emptyLines]

theorem external_sum (ht : (2:F) ≠ 0) (hs : A ⊆ exterior F) :
    2*(∑ l ∈ emptyLines F,multiplicity A l) = A.card*(Fintype.card F-1) := by
  rw [flags_count,mul_sum]
  exact (sum_congr rfl (g:=fun _ => Fintype.card F-1)
    (fun _ hp => (ext_pencil ht (hs hp)).2)).trans (by simp)

end Larger

end OddSecants
