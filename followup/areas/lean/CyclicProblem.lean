import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

/-- Twice the signed area of three points, in the given coefficient ring. -/
def det {R : Type*} [CommRing R] (A B C : R × R) : R :=
  (B.1-A.1)*(C.2-A.2) - (B.2-A.2)*(C.1-A.1)

/-- A graph with no zero determinant on any triple of distinct inputs. -/
def Avoids {n : ℕ} (f : ZMod n → ZMod n) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (i,f i) (j,f j) (k,f k) ≠ 0

/-- The zero part of Cooper--Hyatt Question 2, with the A379299 convention. -/
def ZeroCase (n : ℕ) : Prop :=
  ∃ f : Equiv.Perm (ZMod n), Avoids (n:=n) f

def Exceptions (n : ℕ) : Prop :=
  n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 12

def Classification : Prop :=
  ∀ n : ℕ, 0 < n → (ZeroCase n ↔ Exceptions n)

end CyclicTriples
