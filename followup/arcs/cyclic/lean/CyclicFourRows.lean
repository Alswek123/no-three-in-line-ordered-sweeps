import CyclicCluster

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Cross

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
theorem blocked4 (cop : p.Coprime q) (odd : Odd q) (h₁ : p+1 < q) (h₂ : 3*p < q)
    (test : ∀ a c : ZMod q, a ≠ 0 → apart sq (par a c) →
      four ZMod.val sq (par a c) → four ZMod.val (par a c) sq → False) :
    ¬ ExistsGraph (p*q) := by
  intro g
  obtain ⟨f,h⟩ := crt_graph cop g
  rw [← ZMod.card p,← ZMod.card q] at h₁ h₂
  rw [← ZMod.card q] at odd
  have ij : (0:ZMod p) ≠ 1 := zero_ne_one
  obtain ⟨r,a,c,_,ha,u,v,hv⟩ := standard h ij odd h₁
  exact test a c ha hv (force_four (ZMod.val_injective q) h₂ (coloring h ij u v))
    (force_four (ZMod.val_injective q) h₂ (coloring h ij.symm v u))

end Cross
open Cross

local instance q7 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance q11 : Fact (Nat.Prime 11) := ⟨by decide⟩

set_option maxHeartbeats 75000000
set_option maxRecDepth 150000
theorem no14 : ¬ ExistsGraph 14 := by
  exact blocked4 (p:=2) (q:=7) (by decide) ⟨3,rfl⟩ (by decide) (by decide) (by decide +kernel)

private theorem over11 (f : ZMod 11 → Prop) (h0 : f 0) (h1 : f 1) (h2 : f 2) (h3 : f 3) (h4 : f 4) (h5 : f 5) (h6 : f 6) (h7 : f 7) (h8 : f 8) (h9 : f 9) (h10 : f 10) : ∀ x, f x := by
  have all : ∀ x : ZMod 11, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 := by decide +kernel
  intro x
  rcases all x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private abbrev testPair (a : ZMod 11) : Prop :=
  ∀ c, a ≠ 0 → apart sq (par a c) →
    four ZMod.val sq (par a c) → four ZMod.val (par a c) sq → False

private theorem case11_0 : testPair 0 := by decide +kernel
private theorem case11_1 : testPair 1 := by decide +kernel
private theorem case11_2 : testPair 2 := by decide +kernel
private theorem case11_3 : testPair 3 := by decide +kernel
private theorem case11_4 : testPair 4 := by decide +kernel
private theorem case11_5 : testPair 5 := by decide +kernel
private theorem case11_6 : testPair 6 := by decide +kernel
private theorem case11_7 : testPair 7 := by decide +kernel
private theorem case11_8 : testPair 8 := by decide +kernel
private theorem case11_9 : testPair 9 := by decide +kernel
private theorem case11_10 : testPair 10 := by decide +kernel

theorem no33 : ¬ ExistsGraph 33 := by
  exact blocked4 (p:=3) (q:=11) (by decide) ⟨5,rfl⟩ (by decide) (by decide)
    (over11 testPair case11_0 case11_1 case11_2 case11_3 case11_4 case11_5
       case11_6 case11_7 case11_8 case11_9 case11_10)

end CyclicTriples
