import CyclicEightGraph
import CyclicDown

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Slice
abbrev A := ZMod 8
abbrev R := ZMod 16
def down : R →+* A := ZMod.castHom (by decide : 8 ∣ 16) (ZMod 8)
def up (i : A) : R := i.val
def half (x : R) : A := (x.val / 2 : ℕ)
theorem pick_down : ∀ i : A, down (up i) = i := by decide +kernel
theorem up_distinct : ∀ i j : A, 2*up i = 2*up j → i = j := by decide +kernel
theorem down_zero : ∀ x : R, down x = 0 → 2*x = 0 := by decide +kernel
theorem halve : ∀ x : R, 4*down x = 0 → 2*up (half x) = x := by decide +kernel

theorem even_graph {f : R → R} (h : Avoids f) (x : R) :
    Avoids (n:=8) (fun i => down (f (x+2*up i))) := by
  have inj : Function.Injective (fun i => x+2*up i) :=
    fun _ _ e => up_distinct _ _ (add_left_cancel e)
  intro i j k ij ik jk d
  apply h _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk)
  let y := fun u => f (x+2*up u)
  have z : down (det (up i,y i) (up j,y j) (up k,y k)) = 0 := by
    simp only [det,map_sub,map_mul,pick_down,y]
    exact d
  have e := down_zero _ z
  simp only [det,y] at e ⊢
  linear_combination e

theorem opposite {f : R → R} (h : Avoids f) (i : R) :
    4*(down (f (i+8))-down (f i)) = 4 := by
  have e := (four (even_graph h i)).1
  simpa only [show 2*up 4 = 8 by decide, show 2*up 0 = 0 by decide, add_zero] using e

def input (f : R → R) (a : R) (i : A) : R :=
  if 4*down (f (up i)+a*up i) = 0 then up i else up i+8

theorem red_in (f : R → R) (a : R) (i : A) : down (input f a i) = i := by
  unfold input
  split
  · exact pick_down _
  · rw [map_add,pick_down,show down 8 = 0 by decide,add_zero]

def value (f : R → R) (a : R) (i : A) : R := f (input f a i)+a*input f a i

theorem good_value {f : R → R} (h : Avoids f) (a : R) (i : A) :
    4*down (value f a i) = 0 := by
  unfold value input
  split
  · assumption
  · rename_i hn
    have y : ∀ u : A, 4*u ≠ 0 → 4*u + 4 = 0 := by decide +kernel
    have e := y _ hn
    rw [map_add,map_mul] at e ⊢
    rw [map_add,show down 8 = 0 by decide,add_zero]
    linear_combination e + opposite h (up i)

def row (f : R → R) (a : R) (i : A) := half (value f a i)
theorem row_double {f : R → R} (h : Avoids f) (a : R) (i : A) :
    2*up (row f a i) = value f a i := halve _ (good_value h a i)

theorem row_graph {f : R → R} (h : Avoids f) (a : R) : Avoids (n:=8) (row f a) := by
  have inj : Function.Injective (input f a) := Function.LeftInverse.injective (red_in f a)
  intro i j k ij ik jk d
  apply h _ _ _ (inj.ne ij) (inj.ne ik) (inj.ne jk)
  have z : down (det (input f a i,up (row f a i)) (input f a j,up (row f a j))
      (input f a k,up (row f a k))) = 0 := by
    simp only [det,map_sub,map_mul,pick_down,red_in]
    exact d
  have e := down_zero _ z
  simp only [det] at e ⊢
  have r := row_double h a
  unfold value at r
  linear_combination e - (input f a j-input f a i)*(r k-r i) +
    (input f a k-input f a i)*(r j-r i)

theorem agree {f : R → R} (h : Avoids f) {i : A} (hi : 4*i = 0) :
    2*row f 1 i = 2*row f 0 i+i := by
  have k : input f 1 i = input f 0 i := by
    simp only [input,one_mul,zero_mul,add_zero,map_add,pick_down,mul_add,hi]
  have r (a : R) : 2*row f a i = down (f (input f a i))+down a*i := by
    have e := congrArg down (row_double h a i)
    simpa only [value,map_mul,map_add,map_ofNat,pick_down,red_in] using e
  rw [r,r,k,map_zero,map_one,zero_mul,one_mul,add_zero]

theorem no16 : ¬ ExistsGraph 16 := by
  rintro ⟨f,h⟩
  have u := (four (row_graph h 0)).2
  have v := (four (row_graph h 1)).2
  have k : (0:ZMod 8) = 0+2+4+6 := by
    linear_combination u-v+agree h (i:=0) (by decide)+agree h (i:=2) (by decide)+
      agree h (i:=4) (by decide)+agree h (i:=6) (by decide)
  exact (by decide : (0:ZMod 8) ≠ 0+2+4+6) k
end Slice

end CyclicTriples
