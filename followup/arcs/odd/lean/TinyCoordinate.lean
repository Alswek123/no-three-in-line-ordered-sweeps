import TinyGraph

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

theorem as_line (e : clean S (V F)) (hl : 3 ≤ multiplicity S l) :
    ∃ t b : F, l = line t b := by
  have off : ¬Inc l (V F) := fun h => by have := e.2 _ h;omega
  rcases line_cases l with rfl|⟨⟨_|t,b⟩,rfl⟩
  · exact (off (by simp [V])).elim
  · exact (off (by simp [V])).elim
  exact ⟨t,b,rfl⟩

theorem horizontal (e : clean S (V F)) (hl : 3 ≤ multiplicity S l) (h : Inc l (H F)) :
    ∃ b : F, l = line 0 b := by
  obtain ⟨t,b,rfl⟩ := as_line e hl
  have := (affine_inf (some t,b) (some 0)).mp h
  exact ⟨b,by rw [Option.some.inj this]⟩

theorem as_mark (hp : p ∈ graph f g) (i : Inc (line t b) p) (h : t ≠ g) :
    ∃ x, p = mark f x := by
  rcases mem_insert.mp hp with rfl|hp
  · simp [line,V] at i
  rcases mem_insert.mp hp with rfl|hp
  · simp [line,h] at i
  simpa [eq_comm] using hp

theorem nonhorizontal (hh : clean (graph f 0) (H F)) (hl : 3 ≤ multiplicity (graph f 0) (line t b)) :
    t ≠ 0 := by
  rintro rfl
  have := hh.2 (line 0 b) (by simp [line,H])
  omega

theorem point_frequency (f : F → F) (g t i : F) :
    multiplicity (graph f g) (line t (row f t i)) = freq f g i t + 1 := by
  rw [graph_mult,freq_column]

theorem mark_once (h : Solo (graph f g) (line m b) (mark f i)) : once f g i m := by
  have r := (line_inc ..).mp h.inc
  have z := point_frequency f g m i
  rw [r,h.2.1] at z
  refine ⟨by omega,?_⟩
  intro t ne
  by_contra! gt
  have p := h.2.2 (line t (row f t i)) (by rw [point_frequency];omega)
    ((line_inc ..).mpr rfl)
  exact ne (Option.some.inj (congrArg Prod.fst (affine_inj p)))

theorem solo_zero (h : Solo (graph f g) (line 0 b) p)
    {c : F} (hn : ¬ Inc (line 0 c) p) :
    ∃ i, p = mark f i ∧ f i=b ∧ once f g i 0 := by
  have hp := h.sel
  obtain ⟨i,rfl⟩ : ∃ i, p = mark f i := by
    rcases mem_insert.mp hp with rfl|hp
    · have := h.inc; simp [line,V] at this
    rcases mem_insert.mp hp with rfl|hp
    · exact (hn ((affine_inf _ _).mpr ((affine_inf (some 0,b) (some g)).mp h.inc))).elim
    simpa [eq_comm] using hp
  exact ⟨i,rfl,by simpa [row] using (line_inc ..).mp h.inc,mark_once h⟩

end Small

end OddSecants
