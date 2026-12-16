import CyclicCluster

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Cross

local instance pr7 : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev block7 (a c : ZMod 7) : Prop :=
    a ≠ 0 → apart sq (par a c) →
    ∀ d : ZMod 7, d ≠ 0 → ∀ e f : ZMod 7, apart sq (quad d e f) →
      apart (par a c) (quad d e f) →
      three ZMod.val sq (par a c) (quad d e f) →
      three ZMod.val (par a c) sq (quad d e f) → False

set_option maxHeartbeats 70000000
set_option maxRecDepth 100000
private theorem over7 (f : ZMod 7 → Prop) (h0 : f 0) (h1 : f 1) (h2 : f 2) (h3 : f 3) (h4 : f 4) (h5 : f 5) (h6 : f 6) : ∀ x, f x := by
  have all : ∀ x : ZMod 7, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by decide +kernel
  intro x
  rcases all x with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem t00 : block7 0 0 := by decide +kernel
private theorem t01 : block7 0 1 := by decide +kernel
private theorem t02 : block7 0 2 := by decide +kernel
private theorem t03 : block7 0 3 := by decide +kernel
private theorem t04 : block7 0 4 := by decide +kernel
private theorem t05 : block7 0 5 := by decide +kernel
private theorem t06 : block7 0 6 := by decide +kernel
private theorem a0 : ∀ c, block7 0 c :=
  over7 _ t00 t01 t02 t03 t04 t05 t06

private theorem t10 : block7 1 0 := by decide +kernel
private theorem t11 : block7 1 1 := by decide +kernel
private theorem t12 : block7 1 2 := by decide +kernel
private theorem t13 : block7 1 3 := by decide +kernel
private theorem t14 : block7 1 4 := by decide +kernel
private theorem t15 : block7 1 5 := by decide +kernel
private theorem t16 : block7 1 6 := by decide +kernel
private theorem a1 : ∀ c, block7 1 c :=
  over7 _ t10 t11 t12 t13 t14 t15 t16

private theorem t20 : block7 2 0 := by decide +kernel
private theorem t21 : block7 2 1 := by decide +kernel
private theorem t22 : block7 2 2 := by decide +kernel
private theorem t23 : block7 2 3 := by decide +kernel
private theorem t24 : block7 2 4 := by decide +kernel
private theorem t25 : block7 2 5 := by decide +kernel
private theorem t26 : block7 2 6 := by decide +kernel
private theorem a2 : ∀ c, block7 2 c :=
  over7 _ t20 t21 t22 t23 t24 t25 t26

private theorem t30 : block7 3 0 := by decide +kernel
private theorem t31 : block7 3 1 := by decide +kernel
private theorem t32 : block7 3 2 := by decide +kernel
private theorem t33 : block7 3 3 := by decide +kernel
private theorem t34 : block7 3 4 := by decide +kernel
private theorem t35 : block7 3 5 := by decide +kernel
private theorem t36 : block7 3 6 := by decide +kernel
private theorem a3 : ∀ c, block7 3 c :=
  over7 _ t30 t31 t32 t33 t34 t35 t36

private theorem t40 : block7 4 0 := by decide +kernel
private theorem t41 : block7 4 1 := by decide +kernel
private theorem t42 : block7 4 2 := by decide +kernel
private theorem t43 : block7 4 3 := by decide +kernel
private theorem t44 : block7 4 4 := by decide +kernel
private theorem t45 : block7 4 5 := by decide +kernel
private theorem t46 : block7 4 6 := by decide +kernel
private theorem a4 : ∀ c, block7 4 c :=
  over7 _ t40 t41 t42 t43 t44 t45 t46

private theorem t50 : block7 5 0 := by decide +kernel
private theorem t51 : block7 5 1 := by decide +kernel
private theorem t52 : block7 5 2 := by decide +kernel
private theorem t53 : block7 5 3 := by decide +kernel
private theorem t54 : block7 5 4 := by decide +kernel
private theorem t55 : block7 5 5 := by decide +kernel
private theorem t56 : block7 5 6 := by decide +kernel
private theorem a5 : ∀ c, block7 5 c :=
  over7 _ t50 t51 t52 t53 t54 t55 t56

private theorem t60 : block7 6 0 := by decide +kernel
private theorem t61 : block7 6 1 := by decide +kernel
private theorem t62 : block7 6 2 := by decide +kernel
private theorem t63 : block7 6 3 := by decide +kernel
private theorem t64 : block7 6 4 := by decide +kernel
private theorem t65 : block7 6 5 := by decide +kernel
private theorem t66 : block7 6 6 := by decide +kernel
private theorem a6 : ∀ c, block7 6 c :=
  over7 _ t60 t61 t62 t63 t64 t65 t66

private theorem exhaustive7 : ∀ a c, block7 a c :=
  over7 _ a0 a1 a2 a3 a4 a5 a6

theorem no21 : ¬ ExistsGraph 21 := by
  intro g
  obtain ⟨f,h⟩ := crt_graph (p:=3) (q:=7) (by decide) g
  have odd : Odd (Fintype.card (ZMod 7)) := by rw [ZMod.card];exact ⟨3,rfl⟩
  have size : Fintype.card (ZMod 3) + 1 < Fintype.card (ZMod 7) := by
    rw [ZMod.card,ZMod.card];decide
  have large : 2*Fintype.card (ZMod 3) < Fintype.card (ZMod 7) := by
    rw [ZMod.card,ZMod.card];decide
  have ij : (0:ZMod 3) ≠ 1 := by decide
  have ik : (0:ZMod 3) ≠ 2 := by decide
  have jk : (1:ZMod 3) ≠ 2 := by decide
  obtain ⟨r,a,c,hr,ha,u,v,hv⟩ := standard h ij odd size
  obtain ⟨d,e,k,hd,w⟩ := extra h odd 2 hr
  have inj := h.east_inj odd size
  exact exhaustive7 a c ha hv d hd e k (distinct inj ik u w) (distinct inj jk v w)
    (force_three (ZMod.val_injective 7) large (coloring h ij u v) (coloring h ik u w))
    (force_three (ZMod.val_injective 7) large (coloring h ij.symm v u) (coloring h jk v w))
end Cross

end CyclicTriples
