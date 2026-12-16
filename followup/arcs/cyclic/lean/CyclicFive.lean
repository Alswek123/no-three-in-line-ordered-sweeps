import CyclicTriple

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Cross.FiveRows
local instance final5 : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxHeartbeats 70000000
set_option maxRecDepth 100000
private theorem over5 (f : ZMod 5 → Prop) (h0 : f 0) (h1 : f 1) (h2 : f 2) (h3 : f 3) (h4 : f 4) : ∀ x, f x := by
  have all : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide +kernel
  intro x
  rcases all x with rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem t00 : block5 0 0 := by decide +kernel
private theorem t01 : block5 0 1 := by decide +kernel
private theorem t02 : block5 0 2 := by decide +kernel
private theorem t03 : block5 0 3 := by decide +kernel
private theorem t04 : block5 0 4 := by decide +kernel
private theorem a0 : ∀ c, block5 0 c :=
  over5 _ t00 t01 t02 t03 t04

private theorem t10 : block5 1 0 := by decide +kernel
private theorem t11 : block5 1 1 := by decide +kernel
private theorem t12 : block5 1 2 := by decide +kernel
private theorem t13 : block5 1 3 := by decide +kernel
private theorem t14 : block5 1 4 := by decide +kernel
private theorem a1 : ∀ c, block5 1 c :=
  over5 _ t10 t11 t12 t13 t14

private theorem t20 : block5 2 0 := by decide +kernel
private theorem t21 : block5 2 1 := by decide +kernel
private theorem t22 : block5 2 2 := by decide +kernel
private theorem t23 : block5 2 3 := by decide +kernel
private theorem t24 : block5 2 4 := by decide +kernel
private theorem a2 : ∀ c, block5 2 c :=
  over5 _ t20 t21 t22 t23 t24

private theorem t30 : block5 3 0 := by decide +kernel
private theorem t31 : block5 3 1 := by decide +kernel
private theorem t32 : block5 3 2 := by decide +kernel
private theorem t33 : block5 3 3 := by decide +kernel
private theorem t34 : block5 3 4 := by decide +kernel
private theorem a3 : ∀ c, block5 3 c :=
  over5 _ t30 t31 t32 t33 t34

private theorem t40 : block5 4 0 := by decide +kernel
private theorem t41 : block5 4 1 := by decide +kernel
private theorem t42 : block5 4 2 := by decide +kernel
private theorem t43 : block5 4 3 := by decide +kernel
private theorem t44 : block5 4 4 := by decide +kernel
private theorem a4 : ∀ c, block5 4 c :=
  over5 _ t40 t41 t42 t43 t44

theorem no15 : ¬ ExistsGraph 15 :=
  blocked5 (over5 _ a0 a1 a2 a3 a4)
end Cross.FiveRows

end CyclicTriples
