import LargeAbundant

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {ι : Type*} [Fintype ι] {P : Pencil ι K} {B : Finset K}
variable {a : ℕ} {i j : ι} {w : K × K} {x : K}

namespace Pair
variable (Q : Pair P B a)

include Q in
theorem forced [IsAlgClosed K] (h2 : (2:K) ≠ 0) {q : ℕ}
    (hq : RangeQ a q) (hm : Fintype.card ι = q+1+a) :
    ∃ r : Bi K, td r = 2 ∧ ∃ s : Finset ι, s.Nonempty ∧
      Fintype.card ι ≤ s.card + (18*a+3) ∧
      ∀ i ∈ s, ∃ x, Touch r (coords (P.L.line i)) x := by
  obtain ⟨r,v,sr,hr,e⟩ := Q.g_odd h2 hq hm
  have h := Q.abundant hq hm e sr hr
  let S := Q.regular r
  have hs : S.Nonempty := card_pos.mp (show 0 < (Q.regular r).card by omega)
  obtain ⟨i,hi⟩ := hs
  have even := (Q.reg_contact e hr hi).1
  have htwo : td r = 2 := by
    by_contra ne
    let f : ι → K × K := fun j => coords (P.L.line j)
    have inj : Function.Injective f := by
      intro j k he
      apply by_contra
      intro nj
      apply P.L.different nj
      have eq := congrArg lineAt he
      simp only [f,line_coords (P.L.small _)] at eq
      exact eq
    have d : td r = 2*(td r / 2) := by omega
    have t := contact_bound h2 d (by omega) (S.image f) (by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
      exact (Q.reg_contact e hr hj).2)
    rw [card_image_of_injective _ inj] at t
    exact (not_le_of_gt h) t
  refine ⟨r,htwo,S,⟨i,hi⟩,?_,?_⟩
  · have m := Q.reg_count e sr hr
    rw [htwo] at m
    unfold S
    omega
  intro j hj
  obtain ⟨T,t,hc⟩ := (Q.reg_contact e hr hj).2
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  exact ⟨x,hc _ hx⟩

end Pair

end Larger

end OddSecants
