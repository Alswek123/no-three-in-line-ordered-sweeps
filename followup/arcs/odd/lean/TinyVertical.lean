import TinySides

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

omit [Field F] in
theorem parameterize {W : Finset (PG F)} (n : W.card = 3) (k : F → PG F)
    (inj : Function.Injective k) (into : ∀ p ∈ W, ∃ t, k t = p) :
    ∃ A : Finset F, A.card = 3 ∧ W = A.image k := by
  let A := univ.filter (fun t => k t ∈ W)
  have eq : W = A.image k := by
    ext p
    constructor
    · intro hp
      obtain ⟨t,e⟩ := into _ hp
      exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,e.symm ▸ hp⟩,e⟩
    intro hp
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp ht).2
  exact ⟨A,by rw [← card_image_of_injective A inj,← eq,n],eq⟩

def upright (b : F) := affine (none,b)
def atX (b y : F) : PG F := .inl (b,y)
def atY (b x : F) : PG F := .inl (x,b)
def far (m : F) : PG F := .inr (some m)

theorem choice_inf (l : PG F) (il : Inc l (V F)) (h : l ≠ infinity F) :
    ∃ u, l = upright u := by
  rcases line_cases l with pr|⟨⟨_|t,b⟩,rfl⟩
  · contradiction
  · exact ⟨b,rfl⟩
  simp [V] at il

theorem param_vert (T : Projectivity F) (h : (pts S a).card = 3)
    (u : F) (e : T.pullback.act (upright u) = a)
    (off : V F ∉ (pts S a).image T.act) :
    ∃ A : Finset F, A.card = 3 ∧ (pts S a).image T.act = A.image (atX u) := by
  apply parameterize (by rw [card_image_of_injective _ T.act_inj,h]) _ (by
    intro x y eq
    exact congrArg Prod.snd (Sum.inl.inj eq))
  intro p hp
  have ne : p ≠ V F := by rintro rfl;contradiction
  have r : Inc (upright u) p := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rw [← T.inc,e];exact (pts_mem.mp hx).2
  rcases p with ⟨x,y⟩|(_|m)
  · simp [upright,intercept] at r
    exact ⟨y,by rw [r];rfl⟩
  · exact (ne rfl).elim
  simp [upright] at r

theorem param_inf (T : Projectivity F) (h : (pts S a).card = 3)
    (e : T.pullback.act (infinity F) = a)
    (off : V F ∉ (pts S a).image T.act) :
    ∃ A : Finset F, A.card = 3 ∧ (pts S a).image T.act = A.image far := by
  apply parameterize (by rw [card_image_of_injective _ T.act_inj,h]) _ (by
    intro x y eq; exact Option.some.inj (Sum.inr.inj eq))
  intro p hp
  have ne : p ≠ V F := by rintro rfl;contradiction
  have r : Inc (infinity F) p := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rw [← T.inc,e];exact (pts_mem.mp hx).2
  rcases p with p|(_|m)
  · exact (infinity_inl _ r).elim
  · exact (ne rfl).elim
  exact ⟨m,rfl⟩

theorem param_hor (T : Projectivity F) (h : (pts S a).card = 3)
    (e : T.pullback.act (line 0 0) = a)
    (off : H F ∉ (pts S a).image T.act) :
    ∃ A : Finset F, A.card = 3 ∧ (pts S a).image T.act = A.image (atY 0) := by
  apply parameterize (by rw [card_image_of_injective _ T.act_inj,h]) _ (by
    intro x y eq;exact congrArg Prod.fst (Sum.inl.inj eq))
  intro p hp
  have ne : p ≠ H F := by rintro rfl;contradiction
  have r : Inc (line 0 0) p := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    rw [← T.inc,e];exact (pts_mem.mp hx).2
  rcases p with ⟨x,y⟩|(_|m)
  · simp [line,intercept] at r
    exact ⟨x,by rw [r];rfl⟩
  · simp [line] at r
  simp [line] at r
  exact (ne (by rw [← r];rfl)).elim

end Small

end OddSecants
