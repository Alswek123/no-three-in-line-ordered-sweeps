import AreaExamples

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

variable [Field F]

/-- The point at infinity of the parameter line maps to the origin. -/
def oval (d : F) : Option F → F × F
  | none => (0,0)
  | some t => (t/(t^2-d),1/(t^2-d))

theorem missing_square [Fintype F] (h : Odd (Fintype.card F)) :
    ∃ d : F, ∀ t : F, t^2 ≠ d := by
  by_contra! bad
  have hs : Function.Surjective (fun x : F => x^2) := bad
  have hi : Function.Injective (fun x : F => x^2) := Finite.injective_iff_surjective.mpr hs
  have e : (1:F) = -1 := hi (by norm_num : (1:F)^2 = (-1:F)^2)
  apply odd_char h
  linear_combination e

theorem oval_two {d x y : F} (hd : ∀ t, t^2 ≠ d) (h : x ≠ y) :
    det (oval d none) (oval d (some x)) (oval d (some y)) ≠ 0 := by
  have e : det (oval d none) (oval d (some x)) (oval d (some y)) *
      ((x^2-d)*(y^2-d)) = x-y := by
    simp only [det,oval,sub_zero]
    field_simp [sub_ne_zero.mpr (hd x),sub_ne_zero.mpr (hd y)]
  intro hz
  apply sub_ne_zero.mpr h
  rw [← e,hz,zero_mul]

theorem oval_three {d x y z : F} (hd : ∀ t, t^2 ≠ d) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    det (oval d (some x)) (oval d (some y)) (oval d (some z)) ≠ 0 := by
  have e : det (oval d (some x)) (oval d (some y)) (oval d (some z)) *
      ((x^2-d)*(y^2-d)*(z^2-d)) = (x-y)*(x-z)*(y-z) := by
    simp only [det,oval]
    field_simp [sub_ne_zero.mpr (hd x),sub_ne_zero.mpr (hd y),sub_ne_zero.mpr (hd z)]
    ring
  intro hz
  apply mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr xy) (sub_ne_zero.mpr xz)) (sub_ne_zero.mpr yz)
  rw [← e,hz,zero_mul]

theorem oval_cap {d : F} (hd : ∀ t, t^2 ≠ d) : Cap (oval d) := by
  rintro (_|x) (_|y) (_|z) xy xz yz <;> simp only [ne_eq,Option.some.injEq] at xy xz yz
  · exact (xy trivial).elim
  · exact (xy trivial).elim
  · exact (xz trivial).elim
  · exact oval_two hd yz
  · exact (yz trivial).elim
  · intro e
    apply oval_two hd xz
    unfold det at *
    linear_combination -e
  · intro e
    apply oval_two hd xy
    unfold det at *
    linear_combination e
  exact oval_three hd xy xz yz

theorem odd_sharp (hp : p.Prime) (h : 3 ≤ p) : possible p (p+1) := by
  letI : Fact p.Prime := ⟨hp⟩
  have ho : Odd (Fintype.card (ZMod p)) := by rw [ZMod.card];exact hp.odd_of_ne_two (by omega)
  obtain ⟨d,hd⟩ := missing_square ho
  let v := oval d
  let P := fun i : Option (ZMod p) => (((v i).1.val:ℤ),((v i).2.val:ℤ))
  have he (i : Option (ZMod p)) : red p P i = v i := by
    simp only [red,P,Int.cast_natCast,ZMod.natCast_zmod_val]
  have a : Avoid p P := by
    intro i j k ij ik jk u
    have e := (vanishes p P i j k).mpr u
    rw [he,he,he] at e
    exact oval_cap hd i j k ij ik jk e
  exact realize a (by rw [Fintype.card_option,ZMod.card]) (by omega)

end LatticeAreas
