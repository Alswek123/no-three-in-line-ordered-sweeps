import TripleGraph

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

theorem valence_big (ht : (2:F) ≠ 0) (hs : A ⊆ exterior F) (hn : A.Nonempty) :
    ∃ p ∈ A, A.card ≤ 2 * ((neighbors p A).card + (Fintype.card F+1)) := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let m := ∑ l ∈ emptyLines F,multiplicity A l
  have hm : 2*m = A.card*(q-1) := external_sum ht hs
  have pos : 0 < m := by
    have := Nat.mul_pos (card_pos.mpr hn) (show 0 < q-1 by omega)
    omega
  obtain ⟨p,hp,he⟩ := exists_max_image A (valence A) hn
  have h : m^2 ≤ (emptyLines F).card * (A.card * valence A p) := by
    apply (graph_moment A).trans
    exact Nat.mul_le_mul_left _ ((sum_le_sum he).trans (by simp))
  have e : 2*(emptyLines F).card = q*(q-1) := empty_count ht
  have u : 2*(m*m) ≤ 2*((emptyLines F).card * (A.card*valence A p)) := by
    rw [← sq];exact Nat.mul_le_mul_left 2 h
  have v : 2*((emptyLines F).card * (A.card*valence A p)) =
      2*(m*(q*valence A p)) := by
    rw [← mul_assoc,e]
    calc
      _ = (A.card * (q-1)) * (q*valence A p) := by ring
      _ = _ := by rw [← hm];ring
  rw [v] at u
  have l := Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left u (by decide)) pos
  have ub := Nat.mul_le_mul_right q (neighbor_count p A)
  have hb := (ext_pencil ht (hs hp)).2
  have size : 2*A.card ≤ q*(q+1) :=
    (Nat.mul_le_mul_left 2 (card_le_card hs)).trans (ext_count ht).le
  have h1 : q-1+1=q := by omega
  change 2*_ = q-1 at hb
  refine ⟨p,hp,Nat.le_of_mul_le_mul_left ?_ (show 0 < q by omega)⟩
  change q*A.card ≤ q*(2*((neighbors p A).card + (q+1)))
  nlinarith [congrArg (fun x => x*A.card) h1,congrArg (fun x => q*x) hb,Nat.mul_le_mul_left q (Nat.sub_le q 1)]

theorem chord_budget (ht : (2:F) ≠ 0) (hs : A ⊆ exterior F)
    (R : Finset (PG F)) (p : PG F) (hr : ∀ x ∈ R,linked p x) :
    ∃ B : Finset (PG F), 2*B.card ≤ R.card * (Fintype.card F+1) ∧
     ∀ y ∈ A, y ∉ B → ∀ x ∈ R, ∀ l, Inc l p → Inc l x → ¬Inc l y := by
  have h : ∀ x ∈ R, ∃ l ∈ emptyLines F, Inc l p ∧ Inc l x := fun x hx => (hr x hx).2
  choose! f hf using h
  let g := fun x => exterior F ∩ linePoints (f x)
  refine ⟨R.biUnion g,?_,?_⟩
  · apply (Nat.mul_le_mul_left 2 card_biUnion_le).trans
    rw [mul_sum]
    exact (sum_le_sum (s:=R) (fun x hx => empty_cap ht (hf x hx).1)).trans (by simp)
  intro y hy ny x hx l lp lx ly
  obtain ⟨_,ep,ex⟩ := hf x hx
  have e := card_le_one.mp (lines_inter (hr x hx).1).le (f x)
    (mem_inter.mpr ⟨mem_line.mpr (inc_swap.mp ep),mem_line.mpr (inc_swap.mp ex)⟩) l
    (mem_inter.mpr ⟨mem_line.mpr (inc_swap.mp lp),mem_line.mpr (inc_swap.mp lx)⟩)
  exact ny (mem_biUnion.mpr ⟨x,hx,mem_inter.mpr ⟨hs hy,mem_line.mpr (e.symm ▸ ly)⟩⟩)

end Larger

end OddSecants
