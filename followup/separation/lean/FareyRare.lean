import FareyKeep

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! A global uniqueness conclusion with explicit logarithmic cutoffs. -/

def Occurs (n : ℕ) (S : Board) (p : Vec) (c : Code) : Prop :=
  Good n c ∧ sites p c ⊆ S ∧ (sites p c).card = 3

def UniqueAt (n : ℕ) (S : Board) (p : Vec) (c : Code) (f : Code → Vec) : Prop :=
  ∀ q e, Occurs n S q e → sites p c ≠ sites q e → det (f c) (f e) ≠ 0

def Bands (n L : ℕ) (S : Board) : Prop :=
  ∀ p c, Occurs n S p c →
    (height c.v)^2*L^14 ≤ n ∨ n*L^8 ≤ (height c.v)^2

def Rare (n : ℕ) (S : Board) : Prop :=
  ∀ p c, Occurs n S p c →
    UniqueAt n S p c Code.v ∨ UniqueAt n S p c Code.u

theorem Occurs.mono {n : ℕ} {S R : Board} {p : Vec} {c : Code}
    (o : Occurs n R p c) (h : R ⊆ S) : Occurs n S p c :=
  ⟨o.1,o.2.1.trans h,o.2.2⟩

theorem tall {n L : ℕ} (hn : 0 < n) (hl : 2 ≤ L) {v : Vec}
    (hv : n*L^8 ≤ (height v)^2) : Large n (n/L^6) v := by
  have e : n < (n/L^6+1)*L^6 :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.lt_succ_self _)
  have u : 3 ≤ L^2 := le_trans (show (3:ℕ) ≤ 2^2 by decide) (Nat.pow_le_pow_left hl 2)
  calc
    3*n^2 ≤ L^2*n^2 := Nat.mul_le_mul_right _ u
    _ = n*(n*L^2) := by ring
    _ < ((n/L^6+1)*L^6)*(n*L^2) := Nat.mul_lt_mul_of_pos_right e (by positivity)
    _ = (n/L^6+1)*(n*L^8) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hv

theorem short_forces_tall {n L h d : ℕ} (hn : 0 < n) (hl : 2 ≤ L)
    (a : h^2*L^14 ≤ n) (b : n/L^3 < h*d) : n*L^8 ≤ d^2 := by
  have u := (Nat.div_lt_iff_lt_mul (by positivity)).mp b
  have z := Nat.pow_le_pow_left u.le 2
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    n*(n*L^8) = n^2*L^8 := by ring
    _ ≤ (h*d*L^3)^2*L^8 := Nat.mul_le_mul_right _ z
    _ = (h^2*L^14)*d^2 := by ring
    _ ≤ n*d^2 := Nat.mul_le_mul_right _ a

theorem Far.unique {n T U : ℕ} {S : Board}
    (hf : Far n T U S) {p : Vec} {c : Code} (o : Occurs n S p c) :
    (Large n T c.v → UniqueAt n S p c Code.v) ∧
    (Large n T c.u → UniqueAt n S p c Code.u) := by
  have a (q : Vec) (e : Code) (b : Occurs n S q e) (d : sites p c ≠ sites q e) :=
    large_unique o.1 b.1
      (hf p q c e o.1 b.1 o.2.1 b.2.1 o.2.2 b.2.2 d).1
  exact ⟨fun u q e b d => (a q e b d).1 u,fun u q e b d => (a q e b d).2 u⟩

theorem Far.dichotomy {n L U : ℕ} (hn : 0 < n) (hl : 2 ≤ L) {S : Board}
    (hf : Far n (n/L^6) U S) (w : Wide n (n/L^3) S) (h : Bands n L S) :
    Rare n S := by
  intro p c o
  rcases h p c o with a | a
  · have e := short_forces_tall hn hl a (w p c o.1 o.2.1 o.2.2)
    exact Or.inr ((hf.unique o).2 (tall hn hl e))
  · exact Or.inl ((hf.unique o).1 (tall hn hl a))

theorem Far.directions {n L U : ℕ} (hn : 0 < n) (hl : 2 ≤ L) {S : Board}
    (hf : Far n (n/L^6) U S) (h : ∀ p c, Occurs n S p c → n*L^8 ≤ (height c.v)^2)
    {p : Vec} {c : Code} (o : Occurs n S p c) : UniqueAt n S p c Code.v :=
  (hf.unique o).1 (tall hn hl (h p c o))

theorem Far.shapes {n L U : ℕ} (hn : 0 < n) (hl : 2 ≤ L) {S : Board}
    (hf : Far n (n/L^6) U S) (w : Wide n (n/L^3) S)
    (h : ∀ p c, Occurs n S p c → (height c.v)^2*L^14 ≤ n)
    {p : Vec} {c : Code} (o : Occurs n S p c) : UniqueAt n S p c Code.u :=
  (hf.unique o).2 (tall hn hl (short_forces_tall hn hl (h p c o)
    (w p c o.1 o.2.1 o.2.2)))

end Separation
