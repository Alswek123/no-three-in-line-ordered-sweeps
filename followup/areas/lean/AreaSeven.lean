import AreaCover

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

open Four

abbrev clearOf [Field F] (t : F) (P : F × F) : Prop :=
  ∀ x : F, domain t x → ∀ y : F, domain t y → x ≠ y →
    det (standardPt t x) (standardPt t y) P ≠ 0

abbrev compatible [Field F] (t s : F) : Prop :=
  ∀ z : F, domain s z → clearOf t (standardPt s z)

namespace Seven
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

set_option maxHeartbeats 50000000
set_option maxRecDepth 64000

private def point (t x : ZMod 7) : ZMod 7 × ZMod 7 := (x,(1-t)*x*(x-t)^5)

private lemma agrees (t x : ZMod 7) (u : domain t x) : standardPt t x = point t x := by
  have pow6 : ∀ a : ZMod 7, a ≠ 0 → a^6 = 1 := by decide +kernel
  have e : (x-t)^6 = 1 := pow6 _ (sub_ne_zero.mpr u.2.2)
  refine Prod.ext rfl ?_
  change (1-t)*x/(x-t) = (1-t)*x*(x-t)^5
  apply (div_eq_iff (sub_ne_zero.mpr u.2.2)).mpr
  linear_combination -((1-t)*x)*e

private abbrev away (t : ZMod 7) (P : ZMod 7 × ZMod 7) : Prop :=
  ∀ x : ZMod 7, domain t x → ∀ y : ZMod 7, domain t y → x ≠ y →
    det (point t x) (point t y) P ≠ 0

private abbrev apart (t s : ZMod 7) : Prop :=
  ∀ z : ZMod 7, domain s z → away t (point s z)

private theorem away_of {t : ZMod 7} {P : ZMod 7 × ZMod 7} (h : clearOf t P) : away t P := by
  intro x hx y hy ne
  rw [← agrees t x hx,← agrees t y hy]
  exact h x hx y hy ne

private theorem apart_of {t s : ZMod 7} (h : compatible t s) : apart t s := by
  intro z hz
  rw [← agrees s z hz]
  exact away_of (h z hz)

private theorem classify :
    ∀ t : ZMod 7, t ≠ 0 → t ≠ 1 → ∀ s : ZMod 7, s ≠ 0 → s ≠ 1 →
      t ≠ s → apart t s → apart s t →
        (t = 3 ∧ s = 5) ∨ (t = 5 ∧ s = 3) := by
  decide +kernel

private theorem exclude :
    ∀ x y : ZMod 7, x ≠ 0 → y ≠ 0 → x ≠ 1 → y ≠ 1 → x ≠ y →
      away 3 (x,y) → away 5 (x,y) → False := by
  decide +kernel

theorem impossible {t s : ZMod 7} (t0 : t ≠ 0) (t1 : t ≠ 1) (s0 : s ≠ 0) (s1 : s ≠ 1)
    (ts : t ≠ s) (a : compatible t s) (b : compatible s t)
    {P : ZMod 7 × ZMod 7} (h : legal P) (r : clearOf t P) (u : clearOf s P) : False := by
  obtain ⟨x,y⟩ := P
  have z := exclude x y h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  rcases classify t t0 t1 s s0 s1 ts (apart_of a) (apart_of b) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact z (away_of r) (away_of u)
  exact z (away_of u) (away_of r)
end Seven

end LatticeAreas
