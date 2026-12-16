import CyclicCluster

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Cross
local instance pr5 : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev Five := ZMod 5
abbrev Col := ZMod 3
abbrev Poly5 := Five → Five
abbrev Paint := Five → Col

def paint (a b c d e : Col) (x : Five) : Col :=
  match x.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

abbrev join (u v w : Poly5) (i j : Five) (a b : Col) : Prop :=
  a = b → miss u v i j ∧ miss u w i j

def allPaint (u v w : Poly5) (a : Col) (P : Paint → Prop) : Prop :=
  ∀ b, join u v w 0 1 a b →
  ∀ c, join u v w 0 2 a c → join u v w 1 2 b c →
  ∀ d, join u v w 0 3 a d → join u v w 1 3 b d → join u v w 2 3 c d →
  ∀ e, join u v w 0 4 a e → join u v w 1 4 b e → join u v w 2 4 c e → join u v w 3 4 d e →
  P (paint a b c d e)

instance (u v w : Poly5) (a : Col) (P : Paint → Prop) [h : ∀ g, Decidable (P g)] :
    Decidable (allPaint u v w a P) := by
  unfold allPaint
  infer_instance

theorem anyPaint {u v w : Poly5} {a : Col} {P : Paint → Prop} (f : Paint)
    (z : f 0 = a) (p : proper u v f) (q : proper u w f)
    (h : allPaint u v w a P) : P f := by
  have hk (i j : Five) (ne : i ≠ j) : join u v w i j (f i) (f j) :=
    fun e => ⟨p i j ne e,q i j ne e⟩
  have eq : paint (f 0) (f 1) (f 2) (f 3) (f 4) = f := by
    ext x : 1
    have r : ∀ i : Five, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide +kernel
    rcases r x with rfl|rfl|rfl|rfl|rfl <;> rfl
  subst a
  have t := h
    (f 1)
    (hk 0 1 (by decide))
    (f 2)
    (hk 0 2 (by decide))
    (hk 1 2 (by decide))
    (f 3)
    (hk 0 3 (by decide))
    (hk 1 3 (by decide))
    (hk 2 3 (by decide))
    (f 4)
    (hk 0 4 (by decide))
    (hk 1 4 (by decide))
    (hk 2 4 (by decide))
    (hk 3 4 (by decide))
  exact eq ▸ t

def ban5 (u v w : Poly5) : Prop :=
  allPaint u v w 0 fun X =>
    allPaint v u w 0 fun Y =>
      ∀ a, allPaint w u v a fun Z =>
        ∃ x y z, det (x,u x) (y,v y) (z,w z) = 0 ∧
          det (0,X x) (1,Y y) (2,Z z) = 0

instance (u v w : Poly5) : Decidable (ban5 u v w) := by
  unfold ban5
  infer_instance

abbrev block5 (a c : Five) : Prop :=
    a ≠ 0 → apart sq (par a c) →
    ∀ d : Five, d ≠ 0 → ∀ e f : Five, apart sq (quad d e f) →
      apart (par a c) (quad d e f) → ban5 sq (par a c) (quad d e f)

end Cross

end CyclicTriples
