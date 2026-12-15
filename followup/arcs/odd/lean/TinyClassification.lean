import TinyConic

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}
variable {a c d e r : PG F}

def Exceptional (S : Finset (PG F)) :=
  Fintype.card F = 7 ∧ ∃ T : Projectivity F, S.image T.act = exceptional F

theorem Hub.move (h : Hub S) (T : Projectivity F) : Hub (S.image T.act) := by
  obtain ⟨p,hp,c⟩ := h
  refine ⟨T.act p,mem_image_of_mem _ hp,fun l hl => ?_⟩
  rw [T.multi] at hl
  rw [T.multi,← T.inc]
  exact c _ hl

theorem Exceptional.best (h : Exceptional S) : Opt S ∧ ¬Hub S := by
  obtain ⟨q,T,e⟩ := h
  obtain ⟨a,b⟩ := exceptional_best q
  rw [← e] at a b
  rw [Opt,card_image_of_injective _ T.act_inj,T.invariant] at a
  exact ⟨a,fun g => b (g.move T)⟩

theorem alternative (h : Opt S) : Standard S ∨ Exceptional S := by
  rcases dichotomy h with u|v
  · exact .inl (u.standard h)
  obtain ⟨_,_,_,w⟩ := v.sides h.2.1
  exact .inr ⟨v.1,w.standard⟩

theorem exclusive (a : Exceptional S) : ¬ Standard S := fun b =>
  a.best.2 (b.best a.best.1.1).2

theorem Opt.no_four (h : Opt S) (l : PG F) : multiplicity S l ≤ 3 := by
  rcases dichotomy h with hub|g
  · exact hub.small l
  obtain ⟨a,b,c,t⟩ := g.sides h.2.1
  by_contra! u
  have e := heavy_mem.mpr (show 3 ≤ multiplicity S l by omega)
  rw [t.lines] at e
  simp only [mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|rfl
  · exact not_le_of_gt u t.ca.le
  · exact not_le_of_gt u t.cc.le
  exact not_le_of_gt u t.cd'.le

theorem classification (h : Odd (Fintype.card F)) (S : Finset (PG F)) :
    (S.card = Fintype.card F + 2 ∧ (oddSecants S).card = 2*Fintype.card F - 2) ↔
    Standard S ∨ Exceptional S := by
  refine ⟨fun w => alternative ⟨h,w⟩,?_⟩
  rintro (s|e)
  · exact (s.best h).1.2
  exact e.best.1.2

theorem triple_classification (h : Odd (Fintype.card F)) (S : Finset (PG F)) :
    (S.card = Fintype.card F+2 ∧ 2*Larger.triples S = Fintype.card F-1) ↔
    Standard S ∨ Exceptional S := by
  rw [← classification h]
  constructor
  · rintro ⟨sz,e⟩
    have a := (triple_exact (a:=1) le_rfl (.inl rfl) h S sz).mp (by rw [one_mul,e])
    refine ⟨sz,?_⟩
    rw [a.1,target]
    omega
  intro v
  have a : Opt S := ⟨h,v⟩
  exact ⟨a.2.1,a.triples a.no_four⟩

theorem explicit_seven (q : Fintype.card F = 7) :
    exceptional F =
      ({1,2,4} : Finset F).image (fun t => Sum.inl (0,t)) ∪
      ({1,2,4} : Finset F).image (fun t => Sum.inl (t,0)) ∪
      ({1,2,4} : Finset F).image (fun t => Sum.inr (some t)) := by
  rw [exceptional,(roots7 q).1]
  rfl

/-- Classification for q+2 points, including the converse and the
single extra projective class of nine points in order seven. -/
theorem equality_all (h : Odd (Fintype.card F)) (S : Finset (PG F)) :
    (S.card = Fintype.card F+2 ∧ (oddSecants S).card = 2*Fintype.card F-2) ↔
      (∃ C : Finset (PG F), ∃ p : PG F, S = insert p C ∧ p ∉ C ∧
        IsConic C ∧ (tangents C p).card = 2) ∨
      (Fintype.card F = 7 ∧ ∃ T : Projectivity F, S.image T.act =
        ({1,2,4} : Finset F).image (fun t => Sum.inl (0,t)) ∪
        ({1,2,4} : Finset F).image (fun t => Sum.inl (t,0)) ∪
        ({1,2,4} : Finset F).image (fun t => Sum.inr (some t))) := by
  rw [classification h,Exceptional]
  apply or_congr Iff.rfl
  exact and_congr_right fun q => by rw [explicit_seven q]

end Small

end OddSecants
