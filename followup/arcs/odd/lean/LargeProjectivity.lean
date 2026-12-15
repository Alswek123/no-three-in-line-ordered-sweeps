import LargeNear

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

open scoped symmDiff
variable {F : Type*} [Field F] [Fintype F] {p l x : PG F}
variable {A B R : Finset (PG F)}

structure Projectivity (F : Type*) [Field F] extends Change F where
  add : ∀ v w, f (v+w) = f v + f w

namespace Projectivity

variable (T : Projectivity F)

def row (l : Vec F) : Vec F :=
  (pairing l (T.f (1,0,0)),pairing l (T.f (0,1,0)),pairing l (T.f (0,0,1)))

omit [Fintype F] in
theorem adjoint (l p : Vec F) : pairing (T.row l) p = pairing l (T.f p) := by
  have eq : p = p.1 • ((1,0,0):Vec F) + p.2.1 • ((0,1,0):Vec F) +
      p.2.2 • ((0,0,1):Vec F) := by ext <;> simp
  conv_rhs => rw [eq]
  rw [T.add,T.add,T.scale,T.scale,T.scale]
  simp [row,pairing]
  ring

def pullback : Change F where
  f := T.row
  inj := by
    intro l r h
    have e (p : Vec F) : pairing l p = pairing r p := by
      obtain ⟨w,rfl⟩ := Finite.surjective_of_injective T.inj p
      rw [← T.adjoint,← T.adjoint,h]
    exact Prod.ext (by simpa [pairing] using e (1,0,0))
      (Prod.ext (by simpa [pairing] using e (0,1,0)) (by simpa [pairing] using e (0,0,1)))
  scale := by
    intro k p
    ext <;> simp [row,pairing] <;> ring

theorem inc (l p : PG F) :
    Inc (T.pullback.act l) p ↔ Inc l (T.act p) := by
  obtain ⟨a,ha,ea⟩ := T.pullback.act_scale l
  obtain ⟨b,hb,eb⟩ := T.act_scale p
  have left := pair_scale a 1 (T.row (rep l)) (rep p)
  have right := pair_scale 1 b (rep l) (T.f (rep p))
  simp only [mul_one,one_smul] at left
  simp only [one_mul,one_smul] at right
  unfold Inc
  rw [ea,eb]
  change pairing (a • T.row (rep l)) (rep p) = 0 ↔ _
  rw [left,right,T.adjoint,mul_eq_zero,mul_eq_zero,or_iff_right ha,or_iff_right hb]

theorem multi (S : Finset (PG F)) (l : PG F) :
    multiplicity (S.image T.act) l = multiplicity S (T.pullback.act l) := by
  rw [multiplicity,multiplicity,card_filter,card_filter,sum_image T.act_inj.injOn]
  simp only [T.inc]

theorem invariant (S : Finset (PG F)) :
    (oddSecants (S.image T.act)).card = (oddSecants S).card := by
  have e : (oddSecants (S.image T.act)).image T.pullback.act = oddSecants S := by
    ext x
    obtain ⟨y,rfl⟩ := Finite.surjective_of_injective T.pullback.act_inj x
    rw [image_iff _ T.pullback.act_inj]
    simp [oddSecants,T.multi]
  rw [← e,card_image_of_injective _ T.pullback.act_inj]

def after (U : Projectivity F) : Projectivity F where
  f := T.f ∘ U.f
  inj := T.inj.comp U.inj
  scale k v := by simp [T.scale,U.scale]
  add v w := by simp [T.add,U.add]

omit [Fintype F] in
theorem after_act (U : Projectivity F) (p : PG F) :
    (T.after U).act p = T.act (U.act p) := by
  obtain ⟨k,hk,he⟩ := U.act_scale p
  obtain ⟨a,ha,ea⟩ := (T.after U).act_scale p
  obtain ⟨b,hb,eb⟩ := T.act_scale (U.act p)
  apply rep_unique (mul_ne_zero hb hk) ha
  rw [ea,eb,he,T.scale,← mul_smul b k,smul_comm]
  rfl

def chartMap (n : PG F) : Projectivity F where
  toChange := forward n
  add := by
    rintro ⟨x,y,z⟩ ⟨p,q,r⟩
    rcases n with ⟨a,b⟩|(_|m) <;> simp [forward,colMap] <;> ring

end Projectivity

end Larger

end OddSecants
