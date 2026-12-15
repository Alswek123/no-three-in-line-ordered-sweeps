import TinyIncidence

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

def mark (f : F → F) (i : F) : PG F := .inl (i,f i)
def graph (f : F → F) (g : F) : Finset (PG F) :=
  insert (V F) (insert (.inr (some g)) (univ.image (mark f)))

omit [Field F] [Fintype F] in
theorem mark_inj (f : F → F) : Function.Injective (mark f) :=
  fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)

omit [Field F] in
@[simp] theorem mark_mem (f : F → F) (g i : F) : mark f i ∈ graph f g :=
  mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ _)))

@[simp] theorem graph_size (f : F → F) (g : F) :
    (graph f g).card = Fintype.card F+2 := by
  rw [graph,card_insert_of_not_mem (by simp [V,mark]),card_insert_of_not_mem (by simp [mark]),
    card_image_of_injective _ (mark_inj f),card_univ]

theorem as_graph (h : clean S (V F)) (sz : S.card = Fintype.card F+2) :
    ∃ (f : F → F) (g : F), S = graph f g := by
  have e (i : F) : ∃ y : F, Sum.inl (i,y) ∈ S := by
    obtain ⟨p,hp,r,n⟩ := h.partner sz (l:=affine (none,i)) (by simp [V])
    rcases p with ⟨x,y⟩|(_|d)
    · simp [intercept] at r
      exact ⟨y,r ▸ hp⟩
    · exact (n rfl).elim
    simp at r
  choose f hf using e
  obtain ⟨p,hp,r,n⟩ := h.partner sz (l:=infinity F) (by simp [V])
  rcases p with p|(_|g)
  · exact (infinity_inl _ r).elim
  · exact (n rfl).elim
  refine ⟨f,g,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact insert_subset h.1 (insert_subset hp (image_subset_iff.mpr (fun i _ => hf i)))
  rw [graph_size,sz]

theorem as_perm (h : clean S (V F)) (hh : clean S (H F)) (sz : S.card = Fintype.card F+2) :
    ∃ f : F → F, Function.Bijective f ∧ S = graph f 0 := by
  obtain ⟨f,g,rfl⟩ := as_graph h sz
  have ge : g=0 := by simpa [graph,mark,H,V,eq_comm] using hh.1
  subst g
  have onto (y : F) : ∃ i, f i=y := by
    obtain ⟨p,hp,r,ne⟩ := hh.partner sz (l:=affine (some 0,y)) (by simp [H])
    rcases mem_insert.mp hp with rfl|hp
    · simp [V] at r
    rcases mem_insert.mp hp with rfl|hp
    · exact (ne rfl).elim
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact ⟨i,by simpa [mark,intercept] using r⟩
  exact ⟨f,⟨Finite.injective_iff_surjective.mpr onto,onto⟩,rfl⟩

def line (t b : F) := affine (some t,b)
omit [Fintype F] in
@[simp] theorem line_inc (f : F → F) (t b i : F) : Inc (line t b) (mark f i) ↔ row f t i = b :=
  affine_inc _ _

theorem graph_mult (f : F → F) (g t b : F) :
    multiplicity (graph f g) (line t b) =
      (column f t b).card + if g=t then 1 else 0 := by
  rw [multiplicity,graph,card_filter,sum_insert (by simp [V,mark]),sum_insert (by simp [mark]),
    sum_image (mark_inj f).injOn,column,card_filter]
  simp only [line_inc]
  simp [line,V,eq_comm,add_comm]

end Small

end OddSecants
