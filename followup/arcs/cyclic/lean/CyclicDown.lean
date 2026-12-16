import CyclicProblem
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

variable {d s : ℕ} [NeZero d] [NeZero s]

def dropRight (d s : ℕ) : ZMod (d*s) →+* ZMod d :=
  ZMod.castHom (dvd_mul_right d s) (ZMod d)

theorem kill_iff (x : ZMod (d*s)) :
    (s : ZMod (d*s))*x = 0 ↔ dropRight d s x = 0 := by
  obtain ⟨a,rfl⟩ : ∃ a : ℕ, (a : ZMod (d*s)) = x :=
    ⟨x.val, ZMod.natCast_zmod_val x⟩
  rw [map_natCast, ← Nat.cast_mul, CharP.cast_eq_zero_iff _ (d*s),
    CharP.cast_eq_zero_iff _ d, Nat.mul_comm d s, Nat.mul_dvd_mul_iff_left (NeZero.pos s)]

def widen (s : ℕ) (i : ZMod d) : ZMod (d*s) :=
  (s : ZMod (d*s)) * i.val

omit [NeZero s] in
@[simp] theorem drop_val (i : ZMod d) :
    dropRight d s (i.val : ZMod (d*s)) = i := by
  rw [map_natCast, ZMod.natCast_zmod_val]

theorem widen_inj : Function.Injective (widen (d:=d) s) := by
  intro i j e
  unfold widen at e
  rw [← sub_eq_zero, ← mul_sub, kill_iff, map_sub, drop_val, drop_val, sub_eq_zero] at e
  exact e

def mini (f : ZMod (d*s) → ZMod (d*s)) : ZMod d → ZMod d :=
  fun i => dropRight d s (f (widen s i))

theorem descend {f : ZMod (d*s) → ZMod (d*s)} (h : Avoids f) : Avoids (mini f) := by
  intro i j k ij ik jk e
  apply h (widen s i) (widen s j) (widen s k)
    (widen_inj.ne ij) (widen_inj.ne ik) (widen_inj.ne jk)
  change (widen s j-widen s i)*(f (widen s k)-f (widen s i)) -
    (f (widen s j)-f (widen s i))*(widen s k-widen s i) = 0
  have w (x y : ZMod d) : widen s x-widen s y =
      (s : ZMod (d*s))*(x.val-y.val : ZMod (d*s)) := by
    simp only [widen,mul_sub]
  rw [w, w, mul_assoc, mul_left_comm (f (widen s j)-f (widen s i)) (s:ZMod (d*s))]
  simp only [mul_assoc,← mul_sub]
  rw [kill_iff]
  simp only [map_mul,map_sub,drop_val]
  exact e

def ExistsGraph (n : ℕ) := ∃ f : ZMod n → ZMod n, Avoids f

theorem factor {n : ℕ} (hn : 0 < n) (g : ExistsGraph n) (hd : d ∣ n) : ExistsGraph d := by
  obtain ⟨s,rfl⟩ := hd
  haveI : NeZero s := ⟨by intro z; simp [z] at hn⟩
  obtain ⟨f,h⟩ := g
  exact ⟨_,descend h⟩

end CyclicTriples
