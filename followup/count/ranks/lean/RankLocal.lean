import RankInput

open Finset
noncomputable section
namespace Reveal
namespace Ranked

/-! The three factors in one line test are a past witness y,
a candidate z and an atom x deleted by the revelation of z. -/
variable {V : Type}
open scoped Classical

def success (G : V → V → Prop) (x y z : V) : ℝ :=
  if G x y ∧ G y z ∧ G z x then 1 else 0
def exception (G : V → V → Prop) (x y : V) : ℝ := if G x y then 0 else 1

variable (M : Menu) (p : V → ℝ) (q : V → V → ℝ)
  (G : V → V → Prop) (h k : ℝ)

def work (x y z : V) : ℝ :=
  p y * q y z * M.debit (q y x) * success G x y z

def small (x : V) := min (p x) h

theorem from_parent (hp : ∀ x, 0 ≤ p x)
    (hk : 0 ≤ k) (h1 : k ≤ 1) (hh : 0 ≤ h) (hc : h ≤ M.cut M.n)
    (ht : ∀ x y, G x y → k*p y ≤ q x y ∧ k*p x ≤ q y x)
    (x y z : V) :
    k^2*(small p h x*small p h y*small p h z*
      M.rate (small p h x)^3*success G x y z) ≤ work M p q G x y z := by
  unfold work success
  split
  next e =>
    have l := fun x => le_min (hp x) hh
    have le := fun x => min_le_left (p x) h
    have hx := (ht x y e.1).2
    have hz := (ht y z e.2.1).1
    have t := M.use_cube (l x) ((min_le_right _ _).trans hc)
    have dc := M.grows hk h1 ((mul_le_mul_of_nonneg_left (le x) hk).trans hx)
    have a := (mul_le_mul_of_nonneg_left t hk).trans dc
    have b := (mul_le_mul_of_nonneg_left (le z) hk).trans hz
    have d := mul_le_mul (le y) b (mul_nonneg hk (l z)) (hp y)
    have g := mul_le_mul d a
      (mul_nonneg hk (mul_nonneg (l x) (pow_nonneg (div_nonneg (M.nonneg (l x)) (l x)) _)))
      (mul_nonneg (hp y) ((mul_nonneg hk (l z)).trans b))
    unfold small
    linarith only [g]
  next => simp

theorem local_charge (s : Finset V) (hp : ∀ x, 0 ≤ p x)
    (hk : 0 ≤ k) (h1 : k ≤ 1) (hh : 0 ≤ h) (hc : h ≤ M.cut M.n)
    (ht : ∀ x y, G x y → k*p y ≤ q x y ∧ k*p x ≤ q y x)
    {v : ℝ} (hv : 0 ≤ v) :
    k^2*(3*v^2*(∑ x ∈ s, M.b (small p h x))-2*v^3-
      6*v*pairs s (fun x => M.b (small p h x)) (exception G)) ≤
      paid s (work M p q G) := by
  have l : ∀ x, 0 ≤ small p h x := fun x => le_min (hp x) hh
  apply paid_line s (fun x => M.rate (small p h x)) (small p h)
    (fun x => M.b (small p h x)) (exception G) (success G) (work M p q G) k l
    (fun x => div_nonneg (M.nonneg (l x)) (l x)) _ _ _ _
    (from_parent M p q G h k hp hk h1 hh hc ht) (fun x => M.split (l x)) hv
  · intro x y; unfold exception;split <;> norm_num
  · intro x y z; unfold success;split <;> norm_num
  · intro x y z; simp only [success,and_assoc,and_left_comm,and_comm]
  · intro x y z
    by_cases a : G x y <;> by_cases b : G y z <;> by_cases c : G z x <;>
      norm_num [exception,success,a,b,c]

end Ranked
end Reveal
