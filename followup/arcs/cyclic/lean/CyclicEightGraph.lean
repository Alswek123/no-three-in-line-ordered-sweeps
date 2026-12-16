import CyclicPair
import Mathlib.Tactic.LinearCombination

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Slice
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 48000 in
theorem table :
    ∀ a : ZMod 8,
    det (0,0) (1,0) (2,a) ≠ 0 →
    ∀ b : ZMod 8,
    det (0,0) (1,0) (3,b) ≠ 0 →
    det (0,0) (2,a) (3,b) ≠ 0 →
    det (1,0) (2,a) (3,b) ≠ 0 →
    ∀ c : ZMod 8,
    det (0,0) (1,0) (4,c) ≠ 0 →
    det (0,0) (2,a) (4,c) ≠ 0 →
    det (1,0) (2,a) (4,c) ≠ 0 →
    det (0,0) (3,b) (4,c) ≠ 0 →
    det (1,0) (3,b) (4,c) ≠ 0 →
    det (2,a) (3,b) (4,c) ≠ 0 →
    ∀ d : ZMod 8,
    det (0,0) (1,0) (5,d) ≠ 0 →
    det (0,0) (2,a) (5,d) ≠ 0 →
    det (1,0) (2,a) (5,d) ≠ 0 →
    det (0,0) (3,b) (5,d) ≠ 0 →
    det (1,0) (3,b) (5,d) ≠ 0 →
    det (2,a) (3,b) (5,d) ≠ 0 →
    det (0,0) (4,c) (5,d) ≠ 0 →
    det (1,0) (4,c) (5,d) ≠ 0 →
    det (2,a) (4,c) (5,d) ≠ 0 →
    det (3,b) (4,c) (5,d) ≠ 0 →
    ∀ e : ZMod 8,
    det (0,0) (1,0) (6,e) ≠ 0 →
    det (0,0) (2,a) (6,e) ≠ 0 →
    det (1,0) (2,a) (6,e) ≠ 0 →
    det (0,0) (3,b) (6,e) ≠ 0 →
    det (1,0) (3,b) (6,e) ≠ 0 →
    det (2,a) (3,b) (6,e) ≠ 0 →
    det (0,0) (4,c) (6,e) ≠ 0 →
    det (1,0) (4,c) (6,e) ≠ 0 →
    det (2,a) (4,c) (6,e) ≠ 0 →
    det (3,b) (4,c) (6,e) ≠ 0 →
    det (0,0) (5,d) (6,e) ≠ 0 →
    det (1,0) (5,d) (6,e) ≠ 0 →
    det (2,a) (5,d) (6,e) ≠ 0 →
    det (3,b) (5,d) (6,e) ≠ 0 →
    det (4,c) (5,d) (6,e) ≠ 0 →
    ∀ f : ZMod 8,
    det (0,0) (1,0) (7,f) ≠ 0 →
    det (0,0) (2,a) (7,f) ≠ 0 →
    det (1,0) (2,a) (7,f) ≠ 0 →
    det (0,0) (3,b) (7,f) ≠ 0 →
    det (1,0) (3,b) (7,f) ≠ 0 →
    det (2,a) (3,b) (7,f) ≠ 0 →
    det (0,0) (4,c) (7,f) ≠ 0 →
    det (1,0) (4,c) (7,f) ≠ 0 →
    det (2,a) (4,c) (7,f) ≠ 0 →
    det (3,b) (4,c) (7,f) ≠ 0 →
    det (0,0) (5,d) (7,f) ≠ 0 →
    det (1,0) (5,d) (7,f) ≠ 0 →
    det (2,a) (5,d) (7,f) ≠ 0 →
    det (3,b) (5,d) (7,f) ≠ 0 →
    det (4,c) (5,d) (7,f) ≠ 0 →
    det (0,0) (6,e) (7,f) ≠ 0 →
    det (1,0) (6,e) (7,f) ≠ 0 →
    det (2,a) (6,e) (7,f) ≠ 0 →
    det (3,b) (6,e) (7,f) ≠ 0 →
    det (4,c) (6,e) (7,f) ≠ 0 →
    det (5,d) (6,e) (7,f) ≠ 0 →
    4*c = 4 ∧ 2*(a+c+e) = 4 := by
  decide +kernel

theorem four {f : ZMod 8 → ZMod 8} (h : Avoids f) :
    4*(f 4-f 0) = 4 ∧ 2*(f 0+f 2+f 4+f 6) = 4 := by
  let g := fun i => f i-f 0-(f 1-f 0)*i
  have h₀ : g 0 = 0 := by simp [g]
  have h₁ : g 1 = 0 := by simp [g]
  have K (i j k : ZMod 8) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      det (i,g i) (j,g j) (k,g k) ≠ 0 := by
    rw [show det (i,g i) (j,g j) (k,g k) = det (i,f i) (j,f j) (k,f k) by
      simp only [det,g]
      ring]
    exact h i j k ij ik jk
  have key := table
    (g 2)
    (by simpa only [h₀,h₁] using K 0 1 2 (by decide) (by decide) (by decide))
    (g 3)
    (by simpa only [h₀,h₁] using K 0 1 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 2 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 2 3 (by decide) (by decide) (by decide))
    (g 4)
    (by simpa only [h₀,h₁] using K 0 1 4 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 2 4 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 2 4 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 3 4 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 3 4 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 3 4 (by decide) (by decide) (by decide))
    (g 5)
    (by simpa only [h₀,h₁] using K 0 1 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 2 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 2 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 3 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 3 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 3 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 4 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 4 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 4 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 3 4 5 (by decide) (by decide) (by decide))
    (g 6)
    (by simpa only [h₀,h₁] using K 0 1 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 2 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 2 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 3 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 3 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 3 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 4 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 4 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 4 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 3 4 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 5 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 5 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 5 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 3 5 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 5 6 (by decide) (by decide) (by decide))
    (g 7)
    (by simpa only [h₀,h₁] using K 0 1 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 2 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 2 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 3 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 3 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 3 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 4 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 4 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 4 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 3 4 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 5 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 5 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 5 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 3 5 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 5 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 6 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 6 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 6 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 3 6 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 6 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 5 6 7 (by decide) (by decide) (by decide))
  have z : (8:ZMod 8) = 0 := by decide
  obtain ⟨a,b⟩ := key
  unfold g at a b
  constructor
  · linear_combination a + 2*(f 1-f 0)*z
  · linear_combination b + (f 0+3*(f 1-f 0))*z

end Slice

end CyclicTriples
