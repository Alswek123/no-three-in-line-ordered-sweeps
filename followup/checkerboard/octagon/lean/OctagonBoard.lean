import Integral

/-! Integer boards in the original and the rotated coordinates. -/
open Filter Topology
namespace CheckSquare
open Prellberg Prellberg.Conic
noncomputable section

def square (m : ℕ) : Finset Point :=
  Finset.Ico (0 : ℤ) m ×ˢ Finset.Ico (0 : ℤ) m

/-- The centred octagon of side m cut by the four diagonal inequalities.
    Each point has integral coordinates, including when the centre does not. -/
def octagon (m k : ℕ) := (square m).filter (fun a =>
  |2 * (a.1 + a.2 + 1 - (m:ℤ))| ≤ (k:ℤ) ∧ |2 * (a.1 - a.2)| ≤ (k:ℤ))

open scoped Classical in
def most (B : Finset Point) : ℕ :=
  B.powerset.sup (fun S => if _ : noThree S then S.card else 0)

def D (n : ℕ) := max (Dmono n 0) (Dmono n 1)
def F (m : ℕ) := most (square m)
def O (z : ℝ) (m : ℕ) := most (octagon m ⌊(2*m:ℝ)/z⌋₊)

def reaches (d : ℕ → ℕ) (z : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (d n:ℝ)/(n:ℝ)) atTop (𝓝 z)

def conjectureTwo : Prop := ∃ z : ℝ, middleRoot z ∧ reaches D z

def inside (n m : ℕ) (a : Point) : Prop :=
  |a.1 + a.2 + 1 - (n:ℤ)| < m ∧ |a.1 - a.2| < m

instance (n m : ℕ) (a : Point) : Decidable (inside n m a) := by
  unfold inside
  infer_instance

def shear (n m : ℕ) (a : Point) : Point :=
  ((a.1 + a.2 + 1 - (n:ℤ) + m)/2, (a.1 - a.2 + m)/2)

def unfoldBoard (m k : ℕ) (j : ℤ) (a : Point) : Point :=
  (a.1 + a.2 + 1 - (m:ℤ) + k/2 + j, a.1 - a.2 + k/2)

theorem isMax (B : Finset Point) :
    ∃ S ⊆ B, noThree S ∧ S.card = most B := by
  classical
  unfold most
  obtain ⟨S,hs,h⟩ := B.powerset.exists_mem_eq_sup
    ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset B)⟩
    (fun T => if _ : noThree T then T.card else 0)
  rw [h]
  split
  · exact ⟨S,Finset.mem_powerset.mp hs,by assumption,rfl⟩
  · exact ⟨∅,Finset.empty_subset _,by simp [noThree],rfl⟩

theorem maxColour (n : ℕ) :
    ∃ e : ℤ, (e=0 ∨ e=1) ∧ ∃ S ⊆ cells n e, noThree S ∧ S.card = D n := by
  unfold D
  rcases le_total (Dmono n 0) (Dmono n 1) with h|h
  · rw [max_eq_right h]
    exact ⟨1,Or.inr rfl,isMax _⟩
  · rw [max_eq_left h]
    exact ⟨0,Or.inl rfl,isMax _⟩

theorem bound {T B : Finset Point} (h : T ⊆ B) (a : noThree T) :
    T.card ≤ most B := by
  classical
  unfold most
  have b := Finset.le_sup (s:=B.powerset) (f:=fun S => if _ : noThree S then S.card else 0)
    (Finset.mem_powerset.mpr h)
  simpa only [dif_pos a] using b

theorem rowBound (m : ℕ) : F m ≤ 2*m := by
  obtain ⟨T,h,a,c⟩ := isMax (square m)
  have p : ∀ q ∈ T, q.1 ∈ Finset.Ico (0 : ℤ) m :=
    fun q hq => (Finset.mem_product.mp (h hq)).1
  have f := Finset.card_le_mul_card_image_of_maps_to (f:=Prod.fst) p 2
    (fun k _ => by exact_mod_cast intercept a Prod.fst (by intro x y z b d; simp [det,←b,←d]) k)
  simpa [F,c,Int.card_Ico] using f

theorem O_le_F (z : ℝ) (m : ℕ) : O z m ≤ F m := by
  obtain ⟨T,h,a,c⟩ := isMax (octagon m ⌊(2*m:ℝ)/z⌋₊)
  unfold O
  rw [← c]
  exact bound (B:=square m) (h.trans (Finset.filter_subset _ _)) a

end
end CheckSquare
