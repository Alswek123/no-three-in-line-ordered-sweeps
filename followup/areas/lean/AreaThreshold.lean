import AreaFactors

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

theorem alternatives [Fintype I] {P : I → Point} (hm : 0 < m) (a : Avoid m P) :
    Fintype.card I ≤ m ∨
    (m = 1 ∨ m.Prime) ∧ Fintype.card I ≤ m+1 ∨
    (m = 2 ∨ tiny m) ∧ Fintype.card I ≤ m+2 := by
  by_cases u : m=1
  · subst m;exact Or.inr (Or.inl ⟨Or.inl rfl,one _ a⟩)
  by_cases t : m=2
  · subst m;exact Or.inr (Or.inr ⟨Or.inl rfl,crude (m:=2) (by decide) _ a⟩)
  by_cases h : m.Prime
  · exact Or.inr (Or.inl ⟨Or.inr h,prime h (by omega) _ a⟩)
  by_cases ex : tiny m
  · refine Or.inr (Or.inr ⟨Or.inr ex,?_⟩)
    rcases ex with rfl|rfl|rfl
    · exact Remainder.four_bound _ a
    · exact double_odd (q:=3) (by decide) (by decide) _ a
    exact double_odd (q:=5) (by decide) (by decide) _ a
  exact Or.inl (composite (by omega) h ex _ a)

theorem capacity (hm : 0 < m) : Limit m (m+2) := by
  intro J _ P h
  rcases alternatives hm h with u|⟨_,u⟩|⟨_,u⟩ <;> omega

def tripleAt (S : Finset Point) (m : ℕ) : Prop :=
  ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
    (m:ℤ) ∣ det A B C

def general (S : Finset Point) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, A ≠ B → A ≠ C → B ≠ C → det A B C ≠ 0

def area (S : Finset Point) (m : ℕ) : Prop :=
  ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧
    det A B C ≠ 0 ∧ (m:ℤ) ∣ det A B C

theorem residue_limit [Fintype I] (P : I → Point) (hm : 0 < m)
    (h : m+3 ≤ Fintype.card I ∨ 13 ≤ Fintype.card I ∧
      (m+2 ≤ Fintype.card I ∨ ¬m.Prime ∧ m+1 ≤ Fintype.card I)) : ¬Avoid m P := by
  intro a
  rcases alternatives hm a with u|⟨r,u⟩|⟨r,u⟩
  · omega
  · rcases r with e|e
    · omega
    rcases h with _|⟨_,_ | ⟨np,_⟩⟩
    · omega
    · omega
    exact np e
  unfold tiny at r
  omega

theorem threshold (S : Finset Point) (hm : 0 < m)
    (h : m+3 ≤ S.card ∨ 13 ≤ S.card ∧
      (m+2 ≤ S.card ∨ ¬m.Prime ∧ m+1 ≤ S.card)) : tripleAt S m := by
  by_contra bad
  apply residue_limit (fun i : S => i.val) hm (by rwa [Fintype.card_coe])
  intro i j k ij ik jk e
  exact bad ⟨_,i.property,_,j.property,_,k.property,Subtype.val_injective.ne ij,
    Subtype.val_injective.ne ik,Subtype.val_injective.ne jk,e⟩

theorem area_of {S : Finset Point} (g : general S) (e : tripleAt S m) : area S m := by
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz,h⟩ := e
  exact ⟨x,hx,y,hy,z,hz,xy,xz,yz,g x hx y hy z hz xy xz yz,h⟩

/-- Simultaneously every positive integer through N-2 divides the
double area of a triangle on the set. -/
theorem every_modulus (S : Finset (ℤ × ℤ)) (h : 13 ≤ S.card) (g : general S) :
    ∀ m : ℕ, 1 ≤ m → m ≤ S.card-2 → area S m := by
  exact fun m hm k => area_of g (threshold _ hm (Or.inr ⟨h,Or.inl (by omega)⟩))

theorem extra_modulus (S : Finset Point) (h : 13 ≤ S.card) (g : general S)
    (np : ¬ Nat.Prime (S.card-1)) : area S (S.card-1) :=
  area_of g (threshold _ (by omega) (Or.inr ⟨h,Or.inr ⟨np,by omega⟩⟩))

theorem all_sizes (S : Finset Point) (g : general S) :
    ∀ m : ℕ, 1 ≤ m → m ≤ S.card-3 → area S m := by
  exact fun m hm k => area_of g (threshold _ hm (Or.inl (by omega)))

end LatticeAreas
