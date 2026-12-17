import AreaBinary
import AreaParam

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

variable [Fintype I] [Fintype K] [Field F] [Fintype F]
variable {w : I → K} {v : I → F × F} {A B : K}

namespace Binary
variable (b : Binary w v)
include b
theorem rich (A : K) : 3 ≤ (fiber w A).card := by
  let S := (univ : Finset K).erase A
  have sz : S.card = 3 := by unfold S;rw [card_erase_of_mem (mem_univ _),card_univ,b.four]
  have r := sum_le_sum (s:=S) (fun x _ => b.max_size x)
  rw [sum_const,sz,smul_eq_mul] at r
  have e := sum_erase_add (s:=univ) (fun x => (fiber w x).card) (mem_univ A)
  rw [total,b.size] at e
  dsimp only at e
  unfold S at r
  have := b.big
  omega

theorem inj : Function.Injective v := by
  intro i j eq
  have s : 2 < Fintype.card (group w (w i) (w j)) := by
    rw [Fintype.card_coe]
    exact (b.rich (w i)).trans (card_le_card subset_union_left)
  have u : i ∈ group w (w i) (w j) := mem_group.mpr (Or.inl rfl)
  have y : j ∈ group w (w i) (w j) := mem_group.mpr (Or.inr rfl)
  exact congrArg Subtype.val ((b.arc_set _ _).inj s (a₁:=⟨i,u⟩) (a₂:=⟨j,y⟩) eq)

theorem last {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (e : w j = w k) : det (v i) (v j) (v k) ≠ 0 := by
  intro h
  apply b.avoids _ _ _ jk ij.symm ik.symm e
  unfold det at *
  linear_combination h

theorem outer {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (e : w i = w k) : det (v i) (v j) (v k) ≠ 0 := by
  intro h
  apply b.avoids _ _ _ ik ij jk.symm e
  unfold det at *
  linear_combination -h
end Binary

structure Four (w : I → K) (A : K) where
  a : I
  b : I
  c : I
  d : I
  ha : w a = A
  hb : w b = A
  hc : w c = A
  hd : w d = A
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d

omit [Fintype K] in
theorem four_exists (big : 4 ≤ (fiber w A).card) : Nonempty (Four w A) := by
  have h0 := card_pos.mp (show 0 < (fiber w A).card by omega)
  obtain ⟨d,hd⟩ := h0
  have h : 2 < ((fiber w A).erase d).card := by rw [card_erase_of_mem hd];omega
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp h
  obtain ⟨ad,aa⟩ := mem_erase.mp ha
  obtain ⟨bd,bb⟩ := mem_erase.mp hb
  obtain ⟨cd,cc⟩ := mem_erase.mp hc
  exact ⟨a,b,c,d,mem_fiber.mp aa,mem_fiber.mp bb,mem_fiber.mp cc,
    mem_fiber.mp hd,ab,ac,ad,bc,bd,cd⟩

namespace Four
variable (f : Four w A) (b : Binary w v) {i j k : I}

def frame (f : Four w A) (b : Binary w v) : Frame F where
  a := v f.a
  b := v f.b
  c := v f.c
  d := v f.d
  abc := b.avoids _ _ _ f.ab f.ac f.bc (f.ha.trans f.hb.symm)
  dbc := b.avoids _ _ _ f.bd.symm f.cd.symm f.bc (f.hd.trans f.hb.symm)
  adc := b.avoids _ _ _ f.ad f.ac f.cd.symm (f.ha.trans f.hd.symm)
  abd := b.avoids _ _ _ f.ab f.ad f.bd (f.ha.trans f.hb.symm)

def free (f : Four w A) (i : I) := i ≠ f.a ∧ i ≠ f.b ∧ i ≠ f.c
def away (f : Four w A) (i : I) := f.free i ∧ i ≠ f.d
def bases (f : Four w A) : Finset I := {f.a,f.b,f.c}

omit [Fintype I] [Fintype K] in
lemma free_d : f.free f.d := ⟨f.ad.symm,f.bd.symm,f.cd.symm⟩

omit [Fintype I] [Fintype K] in
lemma outside (h : w i ≠ A) : f.away i :=
  ⟨⟨fun e => h (e.symm ▸ f.ha),fun e => h (e.symm ▸ f.hb),fun e => h (e.symm ▸ f.hc)⟩,
    fun e => h (e.symm ▸ f.hd)⟩

lemma near (f : Four w A) (b : Binary w v) (h : f.free i) :
    (f.frame b).near (v i) := by
  exact ⟨b.last h.2.1 h.2.2 f.bc (f.hb.trans f.hc.symm),
    b.outer h.1.symm f.ac h.2.2 (f.ha.trans f.hc.symm),
    b.avoids _ _ _ f.ab h.1.symm h.2.1.symm (f.ha.trans f.hb.symm)⟩

lemma legal_at (f : Four w A) (b : Binary w v) (h : f.away i) :
    legal ((f.frame b).view (v i)) := by
  let M := f.frame b
  have a := f.near b h.1
  have hc : M.X M.d = 1 ∧ M.Y M.d = 1 := Prod.mk.inj M.origin
  have x := M.chordX _ M.d a M.origin_ok
    (b.last h.1.2.1 h.2 f.bd (f.hb.trans f.hd.symm))
  have y := M.chordY _ M.d a M.origin_ok
    (b.outer h.1.1.symm f.ad h.2 (f.ha.trans f.hd.symm))
  rw [hc.1] at x
  rw [hc.2] at y
  exact ⟨(M.nonzero _ a).1,(M.nonzero _ a).2,x,y,
    M.unequal _ a (b.last h.2 h.1.2.2 f.cd.symm (f.hd.trans f.hc.symm))⟩

end Four

end LatticeAreas
