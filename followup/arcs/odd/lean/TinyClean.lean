import TinyCoordinate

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

def cleaners (S : Finset (PG F)) := S.filter (fun p => clean S p)

omit [Fintype F] in
@[simp] theorem cleaners_mem : p ∈ cleaners S ↔ clean S p :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1,h⟩⟩

structure PairClean (S : Finset (PG F)) : Prop where
  size : S.card = Fintype.card F+2
  pair : 2 ≤ (cleaners S).card

theorem PairClean.graph (h : PairClean S) :
    ∃ (T : Projectivity F) (f : F → F), Function.Bijective f ∧ S.image T.act = Small.graph f 0 ∧
      clean (S.image T.act) (V F) ∧ clean (S.image T.act) (H F) := by
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp h.pair
  obtain ⟨T,a,b⟩ := axes_map ne
  have hv := (cleaners_mem.mp hp).move T
  have hh := (cleaners_mem.mp hq).move T
  rw [a] at hv
  rw [b] at hh
  obtain ⟨f,inj,eq⟩ := as_perm hv hh (by rw [card_image_of_injective _ T.act_inj,h.size])
  exact ⟨T,f,inj,eq,hv,hh⟩

theorem graph_not_clean (ht : (2:F) ≠ 0) (hf : Function.Bijective f) (i : F) :
    ¬ clean (graph f 0) (mark f i) := by
  intro h
  have e (t : F) : freq f 0 i t = 1 := by
    have r := h.two (graph_size _ _) ((line_inc f t _ i).mpr rfl)
    rw [point_frequency] at r
    omega
  have : prob f 0 i 0 = normD 0 := by rw [prob_power];simp [e,normD]
  rw [prob_zero hf,normD_value] at this
  apply ht
  linear_combination this

theorem cleaners_le (ht : (2:F) ≠ 0) (sz : S.card = Fintype.card F+2) :
    (cleaners S).card ≤ 2 := by
  by_contra! gt
  have pc : PairClean S := ⟨sz,gt.le⟩
  obtain ⟨T,f,hf,eq,_,_⟩ := pc.graph
  have s : (cleaners S).image T.act ⊆ {V F,H F} := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    have a := (cleaners_mem.mp hx).move T
    rw [eq] at a
    rcases mem_insert.mp a.1 with h|h
    · exact mem_insert.mpr (.inl h)
    rcases mem_insert.mp h with h|h
    · exact mem_insert.mpr (.inr (mem_singleton.mpr h))
    obtain ⟨i,_,he⟩ := mem_image.mp h
    exact (graph_not_clean ht hf i (he.symm ▸ a)).elim
  have k := card_le_card s
  rw [card_image_of_injective _ T.act_inj] at k
  have t := card_insert_le (V F) ({H F} : Finset (PG F))
  rw [card_singleton] at t
  omega

end Small

end OddSecants
