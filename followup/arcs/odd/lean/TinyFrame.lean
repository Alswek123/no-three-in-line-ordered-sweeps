import TinyClose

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

theorem meet {a b : PG F} (ne : a ≠ b) : ∃ c, Inc a c ∧ Inc b c := by
  obtain ⟨c,h⟩ := card_pos.mp (show 0 < (linePoints a ∩ linePoints b).card by
    rw [lines_inter ne]; decide)
  simp only [mem_inter,mem_line] at h
  exact ⟨c,h⟩

theorem unique {a b c d : PG F} (ne : a ≠ b)
    (ac : Inc a c) (bc : Inc b c) (ad : Inc a d) (bd : Inc b d) : c=d :=
  card_le_one.mp (lines_inter ne).le c
    (mem_inter.mpr ⟨mem_line.mpr ac,mem_line.mpr bc⟩) d
    (mem_inter.mpr ⟨mem_line.mpr ad,mem_line.mpr bd⟩)

theorem miss {a b : PG F} (ne : a ≠ b) : ∃ c, Inc a c ∧ ¬ Inc b c := by
  by_contra! h
  have u : linePoints a ⊆ linePoints b :=
    fun _ c => mem_line.mpr (h _ (mem_line.mp c))
  have e := lines_inter ne
  rw [inter_eq_left.mpr u,line_card] at e
  have := Fintype.one_lt_card (α:=F)
  omega

def Frame (a b c : PG F) := ∀ x, Inc a x → Inc b x → ¬ Inc c x

def frame {a b c : PG F} (h : Frame a b c) : Projectivity F where
  f x := (pairing (rep a) x, pairing (rep b) x, pairing (rep c) x)
  inj := by
    intro x y e
    by_contra ne
    simp only [Prod.mk.injEq] at e
    have d (l : PG F) (eq : pairing (rep l) x = pairing (rep l) y) :
        Inc l (normalize (x-y)) := by
      apply inc_swap.mp
      rw [inc_normalize (sub_ne_zero.mpr ne)]
      simp only [pairing,Prod.fst_sub,Prod.snd_sub] at eq ⊢
      linear_combination eq
    exact h _ (d _ e.1) (d _ e.2.1) (d _ e.2.2)
  scale := by intro k p;ext <;> simp [pairing] <;> ring
  add := by intro p q;ext <;> simp [pairing] <;> ring

def V (F : Type*) : PG F := .inr none
def H (F : Type*) [Field F] : PG F := .inr (some 0)

theorem axes_map {a b : PG F} (ab : a ≠ b) :
    ∃ T : Projectivity F, T.act a = V F ∧ T.act b = H F := by
  obtain ⟨l,al,bl⟩ := meet ab
  obtain ⟨u,au,bu⟩ := miss ab
  obtain ⟨v,bv,av⟩ := miss ab.symm
  have r : Frame u v l := by
    intro x ux vx lx
    have ne : u ≠ l := fun h => bu (h.symm ▸ bl)
    have eq := unique ne ux lx (inc_swap.mp au) (inc_swap.mp al)
    exact av (inc_swap.mp (eq ▸ vx : Inc v a))
  refine ⟨frame r,?_,?_⟩
  · have h := inc_swap.mp al
    have k := inc_swap.mp au
    unfold Inc at h k
    simp [Change.act,frame,normalize,h,k,V]
  have h := inc_swap.mp bl
  have k := inc_swap.mp bv
  have n := mt inc_swap.mp bu
  unfold Inc at h k n
  simp [Change.act,frame,normalize,h,k,n,H]

end Small

end OddSecants
