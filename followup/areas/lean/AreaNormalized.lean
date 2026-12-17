import AreaExact

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

variable {d : ℕ} {S : Finset Point}

def commonOn (d : ℕ) (S : Finset Point) : Prop :=
  Common d (fun i : S => i.val)

def oneClass (d : ℕ) (S : Finset Point) : Prop :=
  ∃ e : ℤ, ∀ P ∈ S, (d:ℤ) ∣ P.2-P.1-e

theorem common_of_class (h : oneClass d S) : commonOn d S := by
  obtain ⟨e,H⟩ := h
  intro i j k
  obtain ⟨a,ha⟩ := H _ i.property
  obtain ⟨b,hb⟩ := H _ j.property
  obtain ⟨c,hc⟩ := H _ k.property
  refine ⟨((j.val).1-(i.val).1)*(c-a)-(b-a)*((k.val).1-(i.val).1),?_⟩
  change det i.val j.val k.val = _
  unfold det
  linear_combination ((j.val).1-(i.val).1)*(hc-ha) - ((k.val).1-(i.val).1)*(hb-ha)

/-- All statements persist after cancelling any fixed positive
common divisor from every signed double area. -/
theorem normalized (hd : 0 < d) (hm : 0 < m) (h : boundary m < S.card)
    (g : general S) (hc : commonOn d S) : area S (d*m) := by
  obtain ⟨Q,e⟩ := normalize d hd (fun i : S => i.val) hc
  apply area_of g
  by_contra bad
  have a : Avoid m Q := by
    intro i j k ij ik jk r
    apply bad
    refine ⟨i.val,i.property,j.val,j.property,k.val,k.property,Subtype.val_injective.ne ij,
      Subtype.val_injective.ne ik,Subtype.val_injective.ne jk,?_⟩
    have u : det i.val j.val k.val = d * det (Q i) (Q j) (Q k) := e i j k
    rw [u,Nat.cast_mul]
    exact mul_dvd_mul_left _ r
  have z := upper hm Q a
  rw [Fintype.card_coe] at z
  omega

def stretch (d : ℕ) (X : Point) : Point := (X.1,X.1+(d:ℤ)*X.2)

theorem stretch_det (d : ℕ) (X Y Z : Point) :
    det (stretch d X) (stretch d Y) (stretch d Z) = d*det X Y Z := by
  simp only [stretch,det]
  ring

theorem scaled_example (hd : 0 < d) (ex : possible m n) :
    ∃ S : Finset Point, S.card = n ∧ general S ∧ oneClass d S ∧ ¬area S (d*m) := by
  obtain ⟨U,hn,g,h⟩ := ex
  have dn : (d:ℤ) ≠ 0 := by omega
  have inj : Function.Injective (stretch d) := by
    rintro ⟨x,y⟩ ⟨u,v⟩ eq
    simp [stretch] at eq
    have eu := eq.1
    rw [eu] at eq
    exact Prod.ext eu (mul_left_cancel₀ dn (add_left_cancel eq.2))
  refine ⟨U.image (stretch d),by rw [card_image_of_injective _ inj,hn],?_,?_,?_⟩
  · intro x hx y hy z hz xy xz yz
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
    obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy
    obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hz
    rw [stretch_det]
    exact mul_ne_zero dn (g X hX Y hY Z hZ (ne_of_apply_ne _ xy)
      (ne_of_apply_ne _ xz) (ne_of_apply_ne _ yz))
  · refine ⟨0,?_⟩
    intro X hX
    obtain ⟨x,_,rfl⟩ := mem_image.mp hX
    simp [stretch]
  rintro ⟨x,hx,y,hy,z,hz,xy,xz,yz,_,div⟩
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hx
  obtain ⟨Y,hY,rfl⟩ := mem_image.mp hy
  obtain ⟨Z,hZ,rfl⟩ := mem_image.mp hz
  apply h
  refine ⟨_,hX,_,hY,_,hZ,ne_of_apply_ne _ xy,ne_of_apply_ne _ xz,ne_of_apply_ne _ yz,?_⟩
  obtain ⟨u,hu⟩ := div
  rw [stretch_det,Nat.cast_mul,mul_assoc] at hu
  exact ⟨u,mul_left_cancel₀ dn hu⟩

theorem scaled_iff (hd : 0 < d) (hm : 0 < m) (lt : m < n) :
    (∀ S : Finset Point, S.card = n → general S → oneClass d S → area S (d*m)) ↔
    boundary m < n := by
  constructor
  · intro all
    by_contra! le
    obtain ⟨X,h,g,u,k⟩ := scaled_example hd (sharp_cases hm lt le)
    exact k (all X h g u)
  intro h X hx g u
  exact normalized hd hm (hx.symm ▸ h) g (common_of_class u)

theorem common_iff (hd : 0 < d) (hm : 0 < m) (lt : m < n) :
    (∀ S : Finset Point, S.card = n → general S → commonOn d S → area S (d*m)) ↔
    boundary m < n := by
  constructor
  · intro all
    exact (scaled_iff hd hm lt).mp (fun S h g u => all S h g (common_of_class u))
  intro h X hx g u
  exact normalized hd hm (hx.symm ▸ h) g u

theorem checkerboard_iff (hm : 0 < m) (lt : m < n) :
    (∀ S : Finset Point, S.card = n → general S → oneClass 2 S → area S (2*m)) ↔
    boundary m < n := scaled_iff (by decide) hm lt

theorem every_area (S : Finset Point) (h : 13 ≤ S.card) (g : general S)
    (mono : oneClass 2 S) :
    ∀ m : ℕ, 1 ≤ m → m ≤ S.card-2 → area S (2*m) := by
  intro m hm k
  have lt : m < S.card := by omega
  have b := (classification hm lt).mp (fun T ht gt =>
    every_modulus T (by omega) gt m hm (by omega))
  exact (checkerboard_iff hm lt).mpr b S rfl g mono

end LatticeAreas
