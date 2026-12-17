import BalanceFinite

namespace Balance
open Finset
set_option maxHeartbeats 26000000
set_option maxRecDepth 5000


namespace Example

abbrev Site := Fin 10

def pt (i : Site) : ℕ × ℕ := (2*(i.val/3),2*(i.val%3))

def cross (i j k : Site) :=
  (pt i).1*(pt j).2 + (pt j).1*(pt k).2 + (pt k).1*(pt i).2

def Legal (s : Finset Site) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j → i ≠ k → j ≠ k →
    cross i j k ≠ cross j i k

def R : Finset (ℕ × Finset Site) := {
  (16, {0,1,4,5,9}),
  (199974, {0,1,5,6,8}),
  (99995, {0,2,5,7}),
  (200014, {0,2,6,7}),
  (99995, {0,3,4,7}),
  (300017, {0,5,6,8}),
  (199998, {1,2,3,4}),
  (200022, {1,2,3,7,8}),
  (100011, {1,4,5,6}),
  (199998, {2,3,4,7}),
  (8, {3,5,6,8})}

def target (i : Site) : ℕ :=
  [900011,700021,900027,700021,600018,700021,800024,800024,700021,16][i.val]?.getD 0

theorem coordinates : ∀ i : Site,
    (pt i).1 < 7 ∧ (pt i).2 < 7 ∧ ((pt i).1+(pt i).2)%2 = 0 :=
  by decide +kernel

theorem injective : Function.Injective pt := by
  suffices h : ∀ i j : Site, pt i = pt j → i = j from fun i j => h i j
  decide +kernel

theorem norm : (∑ r ∈ R, r.1) = 1600048 := by decide +kernel

theorem rows : ∀ r ∈ R, Legal r.2 ∧ (r.2.card = 4 ∨ r.2.card = 4+1) := by
  unfold Legal
  decide +kernel

theorem marginals : ∀ i : Site, totalFor R (fun T => i ∈ T) = target i := by
  decide +kernel

theorem count_five : totalFor R (fun T => T.card = 4+1) = 400012 := by
  decide +kernel

theorem target_sum : (∑ i, target i) = 6800204 := by decide +kernel

theorem last_site : (target 9 : ℚ)/1600048 = 1/100003 := by
  have h : target 9 = 16 := by decide +kernel
  rw [h]
  norm_num

/-- Unconditional exact law for the ten indicated sites. -/
theorem exact_example :
    SetLaw Legal (fun i => (target i:ℚ)/1600048) 4 (1/4) := by
  have h := count_law R Legal (D:=1600048) (by decide) norm rows marginals count_five
  norm_num at h
  exact h

end Example
end Balance
