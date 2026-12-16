import CyclicDown
import CyclicPair

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

private theorem over9 (f : ZMod 9 → Prop) (h0 : f 0) (h1 : f 1) (h2 : f 2) (h3 : f 3) (h4 : f 4) (h5 : f 5) (h6 : f 6) (h7 : f 7) (h8 : f 8) : ∀ x, f x := by
  have all : ∀ x : ZMod 9, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by decide +kernel
  intro x
  rcases all x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

set_option maxHeartbeats 32000000
set_option maxRecDepth 65000
private abbrev chunk9 (a : ZMod 9) : Prop :=
    det (0,0) (1,0) (2,a) ≠ 0 →
    ∀ b : ZMod 9,
    det (0,0) (1,0) (3,b) ≠ 0 →
    det (0,0) (2,a) (3,b) ≠ 0 →
    det (1,0) (2,a) (3,b) ≠ 0 →
    ∀ c : ZMod 9,
    det (0,0) (1,0) (4,c) ≠ 0 →
    det (0,0) (2,a) (4,c) ≠ 0 →
    det (1,0) (2,a) (4,c) ≠ 0 →
    det (0,0) (3,b) (4,c) ≠ 0 →
    det (1,0) (3,b) (4,c) ≠ 0 →
    det (2,a) (3,b) (4,c) ≠ 0 →
    ∀ d : ZMod 9,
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
    ∀ e : ZMod 9,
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
    ∀ f : ZMod 9,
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
    False

private theorem f9_0 : chunk9 0 := by decide +kernel
private theorem f9_1 : chunk9 1 := by decide +kernel
private theorem f9_2 : chunk9 2 := by decide +kernel
private theorem f9_3 : chunk9 3 := by decide +kernel
private theorem f9_4 : chunk9 4 := by decide +kernel
private theorem f9_5 : chunk9 5 := by decide +kernel
private theorem f9_6 : chunk9 6 := by decide +kernel
private theorem f9_7 : chunk9 7 := by decide +kernel
private theorem f9_8 : chunk9 8 := by decide +kernel

private theorem table9 : ∀ a, chunk9 a :=
  over9 _ f9_0 f9_1 f9_2 f9_3 f9_4 f9_5 f9_6 f9_7 f9_8

theorem no9 : ¬ ExistsGraph 9 := by
  rintro ⟨f,h⟩
  let g := fun i => f i-f 0-(f 1-f 0)*i
  have h₀ : g 0 = 0 := by simp [g]
  have h₁ : g 1 = 0 := by simp [g]
  have K (i j k : ZMod 9) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      det (i,g i) (j,g j) (k,g k) ≠ 0 := by
    rw [show det (i,g i) (j,g j) (k,g k) = det (i,f i) (j,f j) (k,f k) by
      simp only [det,g]
      ring]
    exact h i j k ij ik jk
  exact table9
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

private theorem over10 (f : ZMod 10 → Prop) (h0 : f 0) (h1 : f 1) (h2 : f 2) (h3 : f 3) (h4 : f 4) (h5 : f 5) (h6 : f 6) (h7 : f 7) (h8 : f 8) (h9 : f 9) : ∀ x, f x := by
  have all : ∀ x : ZMod 10, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by decide +kernel
  intro x
  rcases all x with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

set_option maxHeartbeats 32000000
set_option maxRecDepth 65000
private abbrev chunk10 (a : ZMod 10) : Prop :=
    det (0,0) (1,0) (2,a) ≠ 0 →
    ∀ c : ZMod 10,
    det (0,0) (1,0) (4,c) ≠ 0 →
    det (0,0) (2,a) (4,c) ≠ 0 →
    det (1,0) (2,a) (4,c) ≠ 0 →
    ∀ e : ZMod 10,
    det (0,0) (1,0) (6,e) ≠ 0 →
    det (0,0) (2,a) (6,e) ≠ 0 →
    det (1,0) (2,a) (6,e) ≠ 0 →
    det (0,0) (4,c) (6,e) ≠ 0 →
    det (1,0) (4,c) (6,e) ≠ 0 →
    det (2,a) (4,c) (6,e) ≠ 0 →
    ∀ g : ZMod 10,
    det (0,0) (1,0) (8,g) ≠ 0 →
    det (0,0) (2,a) (8,g) ≠ 0 →
    det (1,0) (2,a) (8,g) ≠ 0 →
    det (0,0) (4,c) (8,g) ≠ 0 →
    det (1,0) (4,c) (8,g) ≠ 0 →
    det (2,a) (4,c) (8,g) ≠ 0 →
    det (0,0) (6,e) (8,g) ≠ 0 →
    det (1,0) (6,e) (8,g) ≠ 0 →
    det (2,a) (6,e) (8,g) ≠ 0 →
    det (4,c) (6,e) (8,g) ≠ 0 →
    ∀ b : ZMod 10,
    det (0,0) (1,0) (3,b) ≠ 0 →
    det (0,0) (2,a) (3,b) ≠ 0 →
    det (1,0) (2,a) (3,b) ≠ 0 →
    det (0,0) (4,c) (3,b) ≠ 0 →
    det (1,0) (4,c) (3,b) ≠ 0 →
    det (2,a) (4,c) (3,b) ≠ 0 →
    det (0,0) (6,e) (3,b) ≠ 0 →
    det (1,0) (6,e) (3,b) ≠ 0 →
    det (2,a) (6,e) (3,b) ≠ 0 →
    det (4,c) (6,e) (3,b) ≠ 0 →
    det (0,0) (8,g) (3,b) ≠ 0 →
    det (1,0) (8,g) (3,b) ≠ 0 →
    det (2,a) (8,g) (3,b) ≠ 0 →
    det (4,c) (8,g) (3,b) ≠ 0 →
    det (6,e) (8,g) (3,b) ≠ 0 →
    ∀ d : ZMod 10,
    det (0,0) (1,0) (5,d) ≠ 0 →
    det (0,0) (2,a) (5,d) ≠ 0 →
    det (1,0) (2,a) (5,d) ≠ 0 →
    det (0,0) (4,c) (5,d) ≠ 0 →
    det (1,0) (4,c) (5,d) ≠ 0 →
    det (2,a) (4,c) (5,d) ≠ 0 →
    det (0,0) (6,e) (5,d) ≠ 0 →
    det (1,0) (6,e) (5,d) ≠ 0 →
    det (2,a) (6,e) (5,d) ≠ 0 →
    det (4,c) (6,e) (5,d) ≠ 0 →
    det (0,0) (8,g) (5,d) ≠ 0 →
    det (1,0) (8,g) (5,d) ≠ 0 →
    det (2,a) (8,g) (5,d) ≠ 0 →
    det (4,c) (8,g) (5,d) ≠ 0 →
    det (6,e) (8,g) (5,d) ≠ 0 →
    det (0,0) (3,b) (5,d) ≠ 0 →
    det (1,0) (3,b) (5,d) ≠ 0 →
    det (2,a) (3,b) (5,d) ≠ 0 →
    det (4,c) (3,b) (5,d) ≠ 0 →
    det (6,e) (3,b) (5,d) ≠ 0 →
    det (8,g) (3,b) (5,d) ≠ 0 →
    ∀ f : ZMod 10,
    det (0,0) (1,0) (7,f) ≠ 0 →
    det (0,0) (2,a) (7,f) ≠ 0 →
    det (1,0) (2,a) (7,f) ≠ 0 →
    det (0,0) (4,c) (7,f) ≠ 0 →
    det (1,0) (4,c) (7,f) ≠ 0 →
    det (2,a) (4,c) (7,f) ≠ 0 →
    det (0,0) (6,e) (7,f) ≠ 0 →
    det (1,0) (6,e) (7,f) ≠ 0 →
    det (2,a) (6,e) (7,f) ≠ 0 →
    det (4,c) (6,e) (7,f) ≠ 0 →
    det (0,0) (8,g) (7,f) ≠ 0 →
    det (1,0) (8,g) (7,f) ≠ 0 →
    det (2,a) (8,g) (7,f) ≠ 0 →
    det (4,c) (8,g) (7,f) ≠ 0 →
    det (6,e) (8,g) (7,f) ≠ 0 →
    det (0,0) (3,b) (7,f) ≠ 0 →
    det (1,0) (3,b) (7,f) ≠ 0 →
    det (2,a) (3,b) (7,f) ≠ 0 →
    det (4,c) (3,b) (7,f) ≠ 0 →
    det (6,e) (3,b) (7,f) ≠ 0 →
    det (8,g) (3,b) (7,f) ≠ 0 →
    det (0,0) (5,d) (7,f) ≠ 0 →
    det (1,0) (5,d) (7,f) ≠ 0 →
    det (2,a) (5,d) (7,f) ≠ 0 →
    det (4,c) (5,d) (7,f) ≠ 0 →
    det (6,e) (5,d) (7,f) ≠ 0 →
    det (8,g) (5,d) (7,f) ≠ 0 →
    det (3,b) (5,d) (7,f) ≠ 0 →
    ∀ u : ZMod 10,
    det (0,0) (1,0) (9,u) ≠ 0 →
    det (0,0) (2,a) (9,u) ≠ 0 →
    det (1,0) (2,a) (9,u) ≠ 0 →
    det (0,0) (4,c) (9,u) ≠ 0 →
    det (1,0) (4,c) (9,u) ≠ 0 →
    det (2,a) (4,c) (9,u) ≠ 0 →
    det (0,0) (6,e) (9,u) ≠ 0 →
    det (1,0) (6,e) (9,u) ≠ 0 →
    det (2,a) (6,e) (9,u) ≠ 0 →
    det (4,c) (6,e) (9,u) ≠ 0 →
    det (0,0) (8,g) (9,u) ≠ 0 →
    det (1,0) (8,g) (9,u) ≠ 0 →
    det (2,a) (8,g) (9,u) ≠ 0 →
    det (4,c) (8,g) (9,u) ≠ 0 →
    det (6,e) (8,g) (9,u) ≠ 0 →
    det (0,0) (3,b) (9,u) ≠ 0 →
    det (1,0) (3,b) (9,u) ≠ 0 →
    det (2,a) (3,b) (9,u) ≠ 0 →
    det (4,c) (3,b) (9,u) ≠ 0 →
    det (6,e) (3,b) (9,u) ≠ 0 →
    det (8,g) (3,b) (9,u) ≠ 0 →
    det (0,0) (5,d) (9,u) ≠ 0 →
    det (1,0) (5,d) (9,u) ≠ 0 →
    det (2,a) (5,d) (9,u) ≠ 0 →
    det (4,c) (5,d) (9,u) ≠ 0 →
    det (6,e) (5,d) (9,u) ≠ 0 →
    det (8,g) (5,d) (9,u) ≠ 0 →
    det (3,b) (5,d) (9,u) ≠ 0 →
    det (0,0) (7,f) (9,u) ≠ 0 →
    det (1,0) (7,f) (9,u) ≠ 0 →
    det (2,a) (7,f) (9,u) ≠ 0 →
    det (4,c) (7,f) (9,u) ≠ 0 →
    det (6,e) (7,f) (9,u) ≠ 0 →
    det (8,g) (7,f) (9,u) ≠ 0 →
    det (3,b) (7,f) (9,u) ≠ 0 →
    det (5,d) (7,f) (9,u) ≠ 0 →
    False

private theorem f10_0 : chunk10 0 := by decide +kernel
private theorem f10_1 : chunk10 1 := by decide +kernel
private theorem f10_2 : chunk10 2 := by decide +kernel
private theorem f10_3 : chunk10 3 := by decide +kernel
private theorem f10_4 : chunk10 4 := by decide +kernel
private theorem f10_5 : chunk10 5 := by decide +kernel
private theorem f10_6 : chunk10 6 := by decide +kernel
private theorem f10_7 : chunk10 7 := by decide +kernel
private theorem f10_8 : chunk10 8 := by decide +kernel
private theorem f10_9 : chunk10 9 := by decide +kernel

private theorem table10 : ∀ a, chunk10 a :=
  over10 _ f10_0 f10_1 f10_2 f10_3 f10_4 f10_5 f10_6 f10_7 f10_8 f10_9

theorem no10 : ¬ ExistsGraph 10 := by
  rintro ⟨f,h⟩
  let g := fun i => f i-f 0-(f 1-f 0)*i
  have h₀ : g 0 = 0 := by simp [g]
  have h₁ : g 1 = 0 := by simp [g]
  have K (i j k : ZMod 10) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
      det (i,g i) (j,g j) (k,g k) ≠ 0 := by
    rw [show det (i,g i) (j,g j) (k,g k) = det (i,f i) (j,f j) (k,f k) by
      simp only [det,g]
      ring]
    exact h i j k ij ik jk
  exact table10
    (g 2)
    (by simpa only [h₀,h₁] using K 0 1 2 (by decide) (by decide) (by decide))
    (g 4)
    (by simpa only [h₀,h₁] using K 0 1 4 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 2 4 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 2 4 (by decide) (by decide) (by decide))
    (g 6)
    (by simpa only [h₀,h₁] using K 0 1 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 2 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 2 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 4 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 4 6 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 4 6 (by decide) (by decide) (by decide))
    (g 8)
    (by simpa only [h₀,h₁] using K 0 1 8 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 2 8 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 2 8 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 4 8 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 4 8 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 4 8 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 6 8 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 6 8 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 6 8 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 6 8 (by decide) (by decide) (by decide))
    (g 3)
    (by simpa only [h₀,h₁] using K 0 1 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 2 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 2 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 4 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 4 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 4 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 6 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 6 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 6 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 6 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 8 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 8 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 8 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 8 3 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 6 8 3 (by decide) (by decide) (by decide))
    (g 5)
    (by simpa only [h₀,h₁] using K 0 1 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 2 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 2 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 4 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 4 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 4 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 6 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 6 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 6 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 6 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 8 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 8 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 8 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 8 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 6 8 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 3 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 3 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 3 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 3 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 6 3 5 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 8 3 5 (by decide) (by decide) (by decide))
    (g 7)
    (by simpa only [h₀,h₁] using K 0 1 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 2 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 2 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 4 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 4 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 4 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 6 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 6 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 6 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 6 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 8 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 8 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 8 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 8 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 6 8 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 3 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 3 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 3 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 3 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 6 3 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 8 3 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 5 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 5 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 5 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 5 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 6 5 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 8 5 7 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 3 5 7 (by decide) (by decide) (by decide))
    (g 9)
    (by simpa only [h₀,h₁] using K 0 1 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 2 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 2 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 4 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 4 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 4 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 6 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 6 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 6 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 6 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 8 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 8 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 8 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 8 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 6 8 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 3 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 3 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 3 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 3 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 6 3 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 8 3 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 5 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 5 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 5 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 5 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 6 5 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 8 5 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 3 5 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 0 7 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 1 7 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 2 7 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 4 7 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 6 7 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 8 7 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 3 7 9 (by decide) (by decide) (by decide))
    (by simpa only [h₀,h₁] using K 5 7 9 (by decide) (by decide) (by decide))

end CyclicTriples
