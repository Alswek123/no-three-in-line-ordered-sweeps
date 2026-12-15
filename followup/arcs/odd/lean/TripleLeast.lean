import TripleAffine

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

theorem least_triples {a : ℕ} (ha : 1 ≤ a) (hq : a = 1 ∨ RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) (hsize : (a-1)*2^a < Fintype.card F) :
    IsLeast {k : ℕ | ∃ S : Finset (PG F), S.card = Fintype.card F+1+a ∧
       triples S = k} (a*(Fintype.card F-1)/2) := by
  constructor
  · obtain ⟨R,f,hR⟩ := family_exists (odd_char h) hsize
    obtain ⟨sz,t⟩ := f.realize (odd_char h)
    rw [hR] at sz t
    exact ⟨_,sz,by omega⟩
  rintro k ⟨S,sz,rfl⟩
  have m := triple_min ha hq h S sz
  omega

theorem affine_min {a : ℕ} (ha : 1 ≤ a) (hq : a = 1 ∨ RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) (S : Finset (F × F))
    (sz : S.card = Fintype.card F+1+a) : a*(Fintype.card F-1) ≤ 2*affTriples S := by
  rw [← embed_triples]
  exact triple_min ha hq h _ ((embed_size _).trans sz)

theorem least_aff_triples {a : ℕ} (ha : 1 ≤ a) (hq : a = 1 ∨ RangeQ a (Fintype.card F))
    (h : Odd (Fintype.card F)) (hsize : (a-1)*2^a < Fintype.card F) :
    IsLeast {k : ℕ | ∃ S : Finset (F × F), S.card = Fintype.card F+1+a ∧
       affTriples S = k} (a*(Fintype.card F-1)/2) := by
  constructor
  · obtain ⟨R,f,hR⟩ := family_exists (odd_char h) hsize
    obtain ⟨sz,t⟩ := f.realize (odd_char h)
    rw [hR] at sz t
    have q : a+2 ≤ Fintype.card F := by
      rcases hq with rfl|hq
      · exact odd_order h
      unfold RangeQ at hq
      omega
    obtain ⟨_,hl⟩ := triple_gap q _ sz t
    obtain ⟨S,c,e⟩ := triple_transfer _ hl
    exact ⟨S,c.trans sz,e.trans (by omega)⟩
  rintro k ⟨S,sz,rfl⟩
  have m := affine_min ha hq h S sz
  omega

theorem triples_q_plus_two (h : Odd (Fintype.card F)) :
    IsLeast {k : ℕ | ∃ S : Finset (PG F), S.card = Fintype.card F+2 ∧ triples S = k}
      ((Fintype.card F-1)/2) ∧
    IsLeast {k : ℕ | ∃ S : Finset (F × F), S.card = Fintype.card F+2 ∧ affTriples S = k}
      ((Fintype.card F-1)/2) := by
  have t : (1-1)*2^1 < Fintype.card F := by have := odd_order h;omega
  simpa only [one_mul] using And.intro (least_triples le_rfl (.inl rfl) h t)
    (least_aff_triples le_rfl (.inl rfl) h t)

end Larger

end OddSecants
