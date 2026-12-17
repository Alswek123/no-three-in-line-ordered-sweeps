import AreaThreshold

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

def possible (m n : ℕ) : Prop :=
  ∃ S : Finset Point, S.card = n ∧ general S ∧ ¬tripleAt S m

theorem Avoid.inj [Fintype I] {P : I → Point} (a : Avoid m P)
    (big : 3 ≤ Fintype.card I) : Function.Injective P := by
  intro i j e
  by_contra ij
  obtain ⟨k,hk,kj⟩ := exists_mem_ne (s:=univ.erase i)
    (by rw [card_erase_of_mem (mem_univ _),card_univ];omega) j
  exact a _ _ _ ij (mem_erase.mp hk).1.symm kj.symm (by simp [det,e])

theorem realize [Fintype I] {P : I → Point} (a : Avoid m P)
    (size : Fintype.card I = n) (big : 3 ≤ n) : possible m n := by
  let S := univ.image P
  have e : ¬tripleAt S m := by
    rintro ⟨x,hx,y,hy,z,hz,xy,xz,yz,h⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    exact a _ _ _ (ne_of_apply_ne P xy) (ne_of_apply_ne P xz) (ne_of_apply_ne P yz) h
  refine ⟨S,?_,?_,e⟩
  · unfold S
    rw [card_image_of_injective _ (a.inj (by omega)),card_univ,size]
  intro x hx y hy z hz xy xz yz bad
  exact e ⟨x,hx,y,hy,z,hz,xy,xz,yz,by rw [bad]; exact dvd_zero _⟩

set_option maxHeartbeats 35000000
set_option maxRecDepth 64000

def example2 (i : Fin 4) : Point := match i.val with
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (1,0)
  | _ => (1,1)

private theorem safe2 :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      det (red 2 example2 i) (red 2 example2 j) (red 2 example2 k) ≠ 0 := by
  decide +kernel

theorem example2_ok : Avoid 2 example2 :=
  fun i j k ij ik jk h => safe2 i j k ij ik jk ((vanishes _ _ _ _ _).mpr h)

def example4 (i : Fin 6) : Point := match i.val with
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (1,0)
  | 3 => (1,2)
  | 4 => (2,1)
  | _ => (2,2)

private theorem safe4 :
    ∀ i j k : Fin 6, i ≠ j → i ≠ k → j ≠ k →
      det (red 4 example4 i) (red 4 example4 j) (red 4 example4 k) ≠ 0 := by
  decide +kernel

theorem example4_ok : Avoid 4 example4 :=
  fun i j k ij ik jk h => safe4 i j k ij ik jk ((vanishes _ _ _ _ _).mpr h)

def example6 (i : Fin 8) : Point := match i.val with
  | 0 => (0,0)
  | 1 => (0,4)
  | 2 => (4,3)
  | 3 => (2,1)
  | 4 => (1,4)
  | 5 => (5,0)
  | 6 => (1,5)
  | _ => (5,5)

private theorem safe6 :
    ∀ i j k : Fin 8, i ≠ j → i ≠ k → j ≠ k →
      det (red 6 example6 i) (red 6 example6 j) (red 6 example6 k) ≠ 0 := by
  decide +kernel

theorem example6_ok : Avoid 6 example6 :=
  fun i j k ij ik jk h => safe6 i j k ij ik jk ((vanishes _ _ _ _ _).mpr h)

def example10 (i : Fin 12) : Point := match i.val with
  | 0 => (0,0)
  | 1 => (0,6)
  | 2 => (6,0)
  | 3 => (6,1)
  | 4 => (2,3)
  | 5 => (4,3)
  | 6 => (1,4)
  | 7 => (7,6)
  | 8 => (9,4)
  | 9 => (7,7)
  | 10 => (3,1)
  | _ => (3,7)

private theorem safe10 :
    ∀ i j k : Fin 12, i ≠ j → i ≠ k → j ≠ k →
      det (red 10 example10 i) (red 10 example10 j) (red 10 example10 k) ≠ 0 := by
  decide +kernel

theorem example10_ok : Avoid 10 example10 :=
  fun i j k ij ik jk h => safe10 i j k ij ik jk ((vanishes _ _ _ _ _).mpr h)

theorem twelve_points : possible 10 12 :=
  realize example10_ok (Fintype.card_fin _) (by decide)

theorem exceptional (h : m=2 ∨ tiny m) : possible m (m+2) := by
  rcases h with rfl|rfl|rfl|rfl
  · exact realize example2_ok (Fintype.card_fin _) (by decide)
  · exact realize example4_ok (Fintype.card_fin _) (by decide)
  · exact realize example6_ok (Fintype.card_fin _) (by decide)
  exact twelve_points

end LatticeAreas
