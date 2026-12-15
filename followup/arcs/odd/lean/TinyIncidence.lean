import TinyFrame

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

def pts (S : Finset (PG F)) (l : PG F) := S.filter (Inc l)
def heavy (S : Finset (PG F)) := univ.filter (fun l => 3 ≤ multiplicity S l)
def clean (S : Finset (PG F)) (p : PG F) := p ∈ S ∧ ∀ l, Inc l p → multiplicity S l ≤ 2
def Solo (S : Finset (PG F)) (l p : PG F) :=
  p ∈ pts S l ∧ multiplicity S l = 3 ∧ ∀ r, 3 ≤ multiplicity S r → Inc r p → r=l

omit [Fintype F] in
@[simp] theorem pts_mem : p ∈ pts S l ↔ p ∈ S ∧ Inc l p := mem_filter

omit [Fintype F] in
@[simp] theorem pts_card (A : Finset (PG F)) (m : PG F) :
    (pts A m).card = multiplicity A m := rfl

@[simp] theorem heavy_mem : l ∈ heavy S ↔ 3 ≤ multiplicity S l := by simp [heavy]

omit [Fintype F] in
theorem Solo.sel (h : Solo S l p) : p ∈ S := (pts_mem.mp h.1).1

omit [Fintype F] in
theorem Solo.inc (h : Solo S l p) : Inc l p := (pts_mem.mp h.1).2

omit [Fintype F] in
theorem Solo.elsewhere (h : Solo S l p) (hy : 3 ≤ multiplicity S y) (ne : l ≠ y) :
    ¬ Inc y p := fun i => ne (h.2.2 y hy i).symm

theorem clean.two (h : clean S p) (sz : S.card = Fintype.card F+2) (i : Inc l p) :
    multiplicity S l = 2 := by
  have s := pinned S p
  rw [sz,if_pos h.1] at s
  have a : (∑ r ∈ linePoints p,multiplicity S r) = ∑ _ ∈ linePoints p, (2:ℕ) := by
    rw [sum_const,smul_eq_mul,line_card,s]
    omega
  exact (sum_eq_sum_iff_of_le (fun r hr => h.2 r (inc_swap.mp (mem_line.mp hr)))).mp a l
    (mem_line.mpr (inc_swap.mp i))

theorem clean.partner (h : clean S p) (sz : S.card = Fintype.card F+2) (i : Inc l p) :
    ∃ y ∈ S, Inc l y ∧ y ≠ p := by
  obtain ⟨y,hy,ne⟩ := exists_ne_of_one_lt_card
    (show 1 < (pts S l).card by rw [pts_card,h.two sz i];decide) p
  exact ⟨y,(pts_mem.mp hy).1,(pts_mem.mp hy).2,ne⟩

theorem clean.move (h : clean S p) (T : Projectivity F) :
    clean (S.image T.act) (T.act p) := by
  refine ⟨mem_image_of_mem _ h.1,fun l hl => ?_⟩
  rw [T.multi]
  exact h.2 _ ((T.inc _ _).mpr hl)

theorem Solo.move (h : Solo S l p) (T : Projectivity F) {r : PG F} (hr : T.pullback.act r=l) :
    Solo (S.image T.act) r (T.act p) := by
  refine ⟨pts_mem.mpr ⟨mem_image_of_mem _ h.sel,?_⟩,?_,?_⟩
  · rw [← T.inc,hr];exact h.inc
  · rw [T.multi,hr,h.2.1]
  intro w hw i
  rw [T.multi] at hw
  exact T.pullback.act_inj ((h.2.2 _ hw ((T.inc _ _).mpr i)).trans hr.symm)

end Small

end OddSecants
