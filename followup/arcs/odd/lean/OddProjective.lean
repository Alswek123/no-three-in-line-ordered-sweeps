import OddAffine

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

/-- Canonical homogeneous coordinates for PG(2,F). Affine (x,y) gives [x:y:1].
At infinity some m gives [1:m:0], and none gives [0:1:0]. The same
type parametrizes line equations by their coefficient triples. -/
abbrev PG (F : Type*) := (F × F) ⊕ Option F
abbrev Vec (F : Type*) := F × F × F

variable {F : Type*} [Field F]

def rep : PG F → Vec F
  | .inl p => (p.1,p.2,1)
  | .inr (some m) => (1,m,0)
  | .inr none => (0,1,0)

def pairing (u v : Vec F) : F := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def Inc (x y : PG F) : Prop := pairing (rep x) (rep y) = 0

theorem inc_swap {x y : PG F} : Inc x y ↔ Inc y x := by
  have e : pairing (rep x) (rep y) = pairing (rep y) (rep x) := by unfold pairing; ring
  unfold Inc
  rw [e]

theorem rep_ne (x : PG F) : rep x ≠ 0 := by
  rcases x with p|(_|m) <;> simp [rep,Prod.ext_iff]

def normalize (v : Vec F) : PG F :=
  if v.2.2 = 0 then
    if v.1 = 0 then .inr none else .inr (some (v.2.1/v.1))
  else .inl (v.1/v.2.2,v.2.1/v.2.2)

theorem canon (p : PG F) {k : F} (hk : k ≠ 0) : normalize (k • rep p) = p := by
  rcases p with ⟨x,y⟩|(_|m) <;> simp [normalize,rep,hk]

theorem rep_unique {p q : PG F} {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : a • rep p = b • rep q) : p = q :=
  (canon p ha).symm.trans ((congrArg normalize e).trans (canon q hb))

theorem canonical {v : Vec F} (h : v ≠ 0) :
    ∃ k : F, k ≠ 0 ∧ rep (normalize v) = k • v := by
  rcases v with ⟨x,y,z⟩
  by_cases hz : z = 0
  · subst z
    by_cases hx : x = 0
    · subst x
      have hy : y ≠ 0 := fun e => h (by rw [e];rfl)
      exact ⟨y⁻¹,inv_ne_zero hy, by simp [rep,normalize,Prod.ext_iff,hy]⟩
    exact ⟨x⁻¹,inv_ne_zero hx, by simp [rep,normalize,Prod.ext_iff,hx,div_eq_inv_mul]⟩
  exact ⟨z⁻¹,inv_ne_zero hz, by simp [rep,normalize,Prod.ext_iff,hz,div_eq_inv_mul]⟩

theorem pair_scale (k l : F) (x y : Vec F) :
    pairing (k • x) (l • y) = k*l*pairing x y := by
  simp [pairing]
  ring

theorem inc_normalize {v : Vec F} (h : v ≠ 0) (p : PG F) :
    Inc (normalize v) p ↔ pairing v (rep p) = 0 := by
  obtain ⟨k,hk,he⟩ := canonical h
  unfold Inc
  rw [he]
  have e : pairing (k • v) (rep p) = k * pairing v (rep p) := by
    simpa using pair_scale k 1 v (rep p)
  rw [e,mul_eq_zero,or_iff_right hk]

/-- Injective degree-one maps used to change projective coordinates. -/
structure Change (F : Type*) [Field F] where
  f : Vec F → Vec F
  inj : Function.Injective f
  scale : ∀ (k : F) x, f (k • x) = k • f x

namespace Change
variable (g : Change F)

theorem nonzero (p : PG F) : g.f (rep p) ≠ 0 := by
  have e : g.f 0 = 0 := by simpa using g.scale 0 0
  exact (g.inj.ne (rep_ne p)).trans_eq e

def act (p : PG F) := normalize (g.f (rep p))

theorem act_inj : Function.Injective g.act := by
  intro p q h
  obtain ⟨a,ha,ea⟩ := canonical (g.nonzero p)
  obtain ⟨b,hb,eb⟩ := canonical (g.nonzero q)
  apply rep_unique ha hb
  apply g.inj
  rw [g.scale,g.scale,← ea,← eb]
  exact congrArg rep h

theorem act_scale (p : PG F) : ∃ k : F, k ≠ 0 ∧ rep (g.act p) = k • g.f (rep p) :=
  canonical (g.nonzero p)

end Change

end OddSecants
