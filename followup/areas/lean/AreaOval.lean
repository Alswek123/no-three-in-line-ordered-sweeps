import AreaFour

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

open Oval
variable [Fintype I] [Fintype K] [Field F] [Fintype F]
variable {w : I → K} {v : I → F × F} {A B C D : K} {i j k : I}

namespace Four
variable {f : Four w A} {b : Binary w v} {t s : F}

omit [Fintype I] [Fintype K] in
lemma fifth (f : Four w A) [Fintype I] (h : 4 < (fiber w A).card) :
    ∃ i, w i = A ∧ f.away i := by
  let S : Finset I := insert f.d f.bases
  have he : S.card = 4 := by
    simp [S,bases,f.ab,f.ac,f.ad.symm,f.bc,f.bd.symm,f.cd.symm]
  have hu : ¬fiber w A ⊆ S := fun e => (Nat.not_le_of_lt (show S.card < (fiber w A).card by omega)) (card_le_card e)
  obtain ⟨i,hi,hn⟩ := not_subset.mp hu
  simp only [S,bases,mem_insert,mem_singleton,not_or] at hn
  exact ⟨i,mem_fiber.mp hi,⟨hn.2.1,hn.2.2.1,hn.2.2.2⟩,hn.1⟩

lemma other (b : Binary w v) (B : K) : ∃ i, w i = B := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (fiber w B).card by have := b.rich B;omega)
  exact ⟨i,mem_fiber.mp hi⟩

def part (f : Four w A) (B : K) := group w A B \ f.bases

omit [Fintype K] in
lemma in_part : i ∈ f.part B ↔ (w i = A ∨ w i = B) ∧ f.free i := by
  simp only [part,mem_sdiff,mem_group,bases,mem_insert,mem_singleton,not_or,free]

omit [Fintype K] in
lemma part_size (f : Four w A) (B : K) :
    (f.part B).card = (group w A B).card-3 := by
  have h : f.bases.card = 3 := by simp [bases,f.ab,f.ac,f.bc]
  have sub : f.bases ⊆ group w A B := by
    intro i hi
    simp only [bases,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> rw [mem_group]
    · exact Or.inl f.ha
    · exact Or.inl f.hb
    exact Or.inl f.hc
  rw [part,card_sdiff sub,h]

structure Chart (f : Four w A) (b : Binary w v) (B : K) (t : F) : Prop where
  ne : A ≠ B
  full : (group w A B).card = Fintype.card F+1
  pos : t ≠ 0
  n1 : t ≠ 1
  eqn : ∀ i ∈ f.part B, onCurve t ((f.frame b).view (v i))

theorem chart (f : Four w A) (b : Binary w v) (ne : A ≠ B)
    (h : (group w A B).card = Fintype.card F+1) : ∃ t, Chart f b B t := by
  have arc := (b.arc_set A B).arc b.odd (by rw [Fintype.card_coe,h])
  obtain ⟨T,inj,conic⟩ := arc.conic b.odd
  have ev (i : I) (hi : w i = A ∨ w i = B) :
      parabEq (T (liftPt (v i))) := conic ⟨i,mem_group.mpr hi⟩
  obtain ⟨r,hr⟩ := other b B
  have rd := f.outside (show w r ≠ A from hr ▸ Ne.symm ne)
  obtain ⟨t,u,k,d⟩ := (f.frame b).curve T inj (ev _ (Or.inl f.ha))
    (ev _ (Or.inl f.hb)) (ev _ (Or.inl f.hc)) (ev _ (Or.inl f.hd))
    (f.near b rd.1) (f.legal_at b rd) (ev r (Or.inr hr))
  refine ⟨t,ne,h,u,k,?_⟩
  intro i hi
  obtain ⟨a,y⟩ := in_part.mp hi
  exact d _ (f.near b y) (ev _ a)

theorem x_ne (f : Four w A) (b : Binary w v) (hi : f.free i) (hj : f.free j)
    (e : w i = A ∨ w i = B) (d : w j = A ∨ w j = B)
    (ij : i ≠ j) : (f.frame b).X (v i) ≠ (f.frame b).X (v j) := by
  apply (f.frame b).chordX _ _ (f.near b hi) (f.near b hj)
  rcases e with h|h
  · exact b.avoids _ _ _ hi.2.1 ij hj.2.1.symm (h.trans f.hb.symm)
  rcases d with r|r
  · exact b.last hi.2.1 ij hj.2.1.symm (f.hb.trans r.symm)
  exact b.outer hi.2.1 ij hj.2.1.symm (h.trans r.symm)

end Four

end LatticeAreas
