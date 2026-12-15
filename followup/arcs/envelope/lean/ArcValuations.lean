import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
The numerical part of the envelope proof. The orders here are integers.
The branch conditions and global degree formulae are explicit hypotheses.
-/
open Finset
namespace PrimeArc

/-- Orders at a branch of a simple component of the envelope.
The coordinates have orders a and b. The last four entries are
the orders of F, the gradient multiplier, the Frobenius determinant
of three vectors and the Frobenius determinant for conics. -/
structure Orders where
  a : ℤ
  b : ℤ
  u : ℤ
  h : ℤ
  v : ℤ
  s : ℤ

def W (x : Orders) : ℤ := x.a+x.b-3

def AtRational (x : Orders) : Prop :=
  x.v = x.a+x.b-1 ∧ (x.u = 0 ∨ x.u = x.a ∨ x.u = x.b) ∧
  5 ≤ x.s ∧ 4*(x.a+x.b)-10 ≤ x.s ∧
  ¬ (x.a = 2 ∧ x.b = 3 ∧ x.u = 2)

def Away (x : Orders) : Prop :=
  x.u = 0 ∧ 0 ≤ x.s ∧ (x.v = x.a-1 ∨
  (x.v = x.b-1 ∧ 2*x.a+4*x.b-10 ≤ x.s))

structure Local (x : Orders) : Prop where
  first : 1 ≤ x.a
  second : x.a < x.b
  cap : 0 ≤ x.u ∧ x.u ≤ 2
  gradient : (x.a-1)*(x.b-1) ≤ x.h
  relation : 2*x.v = 2*x.u+x.h+W x
  cases : AtRational x ∨ Away x

theorem local_estimate {x : Orders} (l : Local x) :
    W x ≤ x.h ∧ 6*W x+5*x.u ≤ 2*x.s := by
  obtain ⟨ha,hb,hu,hh,e,r⟩ := l
  have hn : 0 ≤ x.h := le_trans (mul_nonneg (by omega) (by omega)) hh
  have geom : 2 ≤ x.a → W x ≤ x.h := by
    intro a
    unfold W
    nlinarith [mul_nonneg (show 0 ≤ x.a-2 by omega) (show 0 ≤ x.b-2 by omega)]
  unfold W at e geom ⊢
  rcases r with hr|hr
  · unfold AtRational at hr
    omega
  · unfold Away at hr
    omega

/-- The input sums are the four divisor degrees. -/
theorem combine {ι : Type} (T : Finset ι) (x : ι → Orders) {N p m d K : ℤ}
    (good : ∀ i ∈ T, Local (x i))
    (su : (∑ i ∈ T, (x i).u) = N*m)
    (sh : (∑ i ∈ T, (x i).h) = m*(d-3)-K)
    (sw : (∑ i ∈ T, W (x i)) = 3*m+3*K)
    (ss : (∑ i ∈ T, (x i).s) = 2*m*(p+5)+10*K) :
    4*K ≤ m*(d-6) ∧ 5*N*m ≤ 4*m*p+2*m+2*K := by
  have a := sum_le_sum (s:=T) fun i h => (local_estimate (good i h)).1
  have b := sum_le_sum (s:=T) fun i h => (local_estimate (good i h)).2
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at b
  rw [su,sw,ss] at b
  rw [sh,sw] at a
  constructor <;> linarith only [a,b]

theorem no_high_degree {ι : Type} (T : Finset ι) (x : ι → Orders) {N p m d K : ℤ}
    (hm : 0 < m) (ed : d = 2*(p+2-N))
    (good : ∀ i ∈ T, Local (x i))
    (su : (∑ i ∈ T, (x i).u) = N*m)
    (sh : (∑ i ∈ T, (x i).h) = m*(d-3)-K)
    (sw : (∑ i ∈ T, W (x i)) = 3*m+3*K)
    (ss : (∑ i ∈ T, (x i).s) = 2*m*(p+5)+10*K) :
    6*N ≤ 5*p+1 := by
  obtain ⟨a,b⟩ := combine T x good su sh sw ss
  rw [ed] at a
  apply le_of_mul_le_mul_left _ hm
  linarith only [a,b]

theorem threshold {p N d : ℤ} (hp : 17 ≤ p) (ed : d = 2*(p+2-N))
    (hn : 7*N > 6*(p+1)) :
    3*d-6 < N ∧ 2*d < p ∧ d < N ∧ 5*p+1 < 6*N ∧ p+3 < 2*(N-d+2) := by
  omega

end PrimeArc
