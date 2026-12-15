import TinyOne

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

structure Normal (S : Finset (PG F)) where
  T : Projectivity F
  f : F → F
  perm : Function.Bijective f
  eq : S.image T.act = graph f 0
  vert : clean (graph f 0) (V F)
  hor : clean (graph f 0) (H F)

theorem PairClean.normal (h : PairClean S) : Nonempty (Normal S) := by
  obtain ⟨T,f,hf,eq,a,b⟩ := h.graph
  rw [eq] at a b
  exact ⟨T,f,hf,eq,a,b⟩

namespace Normal
variable (N : Normal S)

def On (l : PG F) (m b : F) :=
  N.T.pullback.act (line m b) = l ∧ m ≠ 0

theorem placed (hl : 3 ≤ multiplicity S l) : ∃ m b, N.On l m b := by
  obtain ⟨w,hw⟩ := Finite.surjective_of_injective N.T.pullback.act_inj l
  have e : 3 ≤ multiplicity (graph N.f 0) w := by rw [← N.eq,N.T.multi,hw];exact hl
  obtain ⟨m,b,rfl⟩ := as_line N.vert e
  exact ⟨m,b,hw,nonhorizontal N.hor e⟩

theorem coords (h : N.On l m b) (hp : p ∈ pts S l) :
    ∃ i, N.T.act p = mark N.f i ∧ row N.f m i = b := by
  have e : Inc (line m b) (N.T.act p) := by rw [← N.T.inc,h.1];exact (pts_mem.mp hp).2
  have sel : N.T.act p ∈ graph N.f 0 := N.eq ▸ mem_image_of_mem _ (pts_mem.mp hp).1
  obtain ⟨i,hi⟩ := as_mark sel e h.2
  rw [hi,line_inc] at e
  exact ⟨i,hi,e⟩

theorem incidence (h : N.On l m b) (e : N.T.act p = mark N.f i) :
    Inc l p ↔ row N.f m i = b := by rw [← h.1,N.T.inc,e,line_inc]

theorem simple (h : N.On l m b) (hp : Solo S l p) (e : N.T.act p = mark N.f i) :
    once N.f 0 i m := by
  have d := hp.move N.T h.1
  rw [N.eq,e] at d
  exact mark_once d

theorem diff (e : N.T.act p = mark N.f i) (d : N.T.act x = mark N.f j) (ne : p ≠ x) :
    i ≠ j := fun s => N.T.act_inj.ne ne (by rw [e,d,s])

theorem mid (h : N.On l m b)
    (hp : Solo S l p) (hx : Solo S l x) (hy : y ∈ pts S l)
    (a : N.T.act p = mark N.f i) (d : N.T.act x = mark N.f j) (c : N.T.act y = mark N.f k)
    (px : p ≠ x) (py : p ≠ y) (xy : x ≠ y) : i+j=2*k :=
  midpoint N.perm (N.simple h hp a) (N.simple h hx d)
    (N.diff a d px) (N.diff a c py) (N.diff d c xy)
    ((N.incidence h a).mp hp.inc) ((N.incidence h d).mp hx.inc)
    ((N.incidence h c).mp (pts_mem.mp hy).2)

end Normal

end Small

end OddSecants
