import GeoIncidence

namespace Heil
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
noncomputable section
variable {n h : ℕ} {i j k : Site n} {L : Finset (Site n)}

/-- Grid points cut out by the line with signed direction d. -/
def slopeLine (i : Site n) (d : ℤ × ℤ) : Finset (Site n) :=
  univ.filter fun k => d.1*((k.2.val:ℤ)-i.2.val) - d.2*((k.1.val:ℤ)-i.1.val) = 0

def stepXY (i j : Site n) : ℤ × ℤ :=
  (((j.1.val:ℤ)-i.1.val) / spread i j, ((j.2.val:ℤ)-i.2.val) / spread i j)

theorem slopeLine_step (hij : i ≠ j) : slopeLine i (stepXY i j) = line i j := by
  have h : (spread i j : ℤ) ≠ 0 := by exact_mod_cast (spread_pos hij).ne'
  ext k
  simp only [slopeLine,mem_filter,mem_univ,true_and,geo_mem_line,stepXY]
  rw [←mul_right_inj' h]
  rw [mul_sub,←mul_assoc,Int.mul_ediv_cancel' (spread_dvd_x i j),
    ←mul_assoc,Int.mul_ediv_cancel' (spread_dvd_y i j),mul_zero]
  rfl

theorem stepXY_max (i j : Site n) :
    max (stepXY i j).1.natAbs (stepXY i j).2.natAbs = height i j := by
  simp only [stepXY,Int.natAbs_ediv_of_dvd _ _ (spread_dvd_x i j),
    Int.natAbs_ediv_of_dvd _ _ (spread_dvd_y i j),natAbs_gap,Int.natAbs_natCast]
  exact normXY_max i j

def lowPencil (i : Site n) (H : ℕ) : Finset (Finset (Site n)) :=
  (univ.filter fun j => i ≠ j ∧ height i j ≤ H).image (line i)

theorem lowPencil_mem : L ∈ lowPencil i h ↔ ∃ j, i ≠ j ∧ height i j ≤ h ∧ line i j = L := by
  simp [lowPencil,and_assoc]

theorem lowPencil_card (i : Site n) (H : ℕ) : (lowPencil i H).card ≤ (2*H+1)^2 := by
  have s : lowPencil i H ⊆ (offsets H ×ˢ offsets H).image (slopeLine i) := by
    intro L hL
    obtain ⟨j,hij,hj,rfl⟩ := lowPencil_mem.mp hL
    have h := (stepXY_max i j).trans_le hj
    exact mem_image.mpr ⟨stepXY i j,mem_product.mpr ⟨offsets_mem (by omega),
      offsets_mem (by omega)⟩,slopeLine_step hij⟩
  apply ((card_le_card s).trans card_image_le).trans
  rw [card_product,sq]
  exact Nat.mul_le_mul (offsets_card H) (offsets_card H)

theorem lowPencil_union_card (v : Site n) (H : ℕ) :
    ((lowPencil v H).biUnion id).card ≤ (2*H+1)^2*n := by
  apply (card_biUnion_le_card_mul _ _ n _).trans
  · exact Nat.mul_le_mul_right _ (lowPencil_card v H)
  · intro L hL
    obtain ⟨j,hvj,_,rfl⟩ := lowPencil_mem.mp hL
    exact line_card hvj

/-- All distinct lattice lines of height exactly h through a given grid point. -/
def pencil (i : Site n) (h : ℕ) : Finset (Finset (Site n)) :=
  (univ.filter fun j => i ≠ j ∧ height i j = h).image (line i)

theorem pencil_mem : L ∈ pencil i h ↔ ∃ j, i ≠ j ∧ height i j = h ∧ line i j = L := by
  simp [pencil,and_assoc]

theorem pencil_line (hij : i ≠ j) : line i j ∈ pencil i (height i j) :=
  pencil_mem.mpr ⟨j,hij,rfl,rfl⟩

def rim (h : ℕ) : Finset (ℤ × ℤ) :=
  (({(h:ℤ),-(h:ℤ)} : Finset ℤ) ×ˢ offsets h) ∪
    (offsets h ×ˢ ({(h:ℤ),-(h:ℤ)} : Finset ℤ))

theorem rim_mem {d : ℤ × ℤ} (e : max d.1.natAbs d.2.natAbs = h) : d ∈ rim h := by
  have t : ∀ z : ℤ, z.natAbs = h → z ∈ ({(h:ℤ),-(h:ℤ)} : Finset ℤ) := by
    intro z hz
    simp only [mem_insert,mem_singleton]
    omega
  apply mem_union.mpr
  rcases le_total d.2.natAbs d.1.natAbs with le|le
  · exact Or.inl (mem_product.mpr ⟨t _ (by omega),offsets_mem (by omega)⟩)
  · exact Or.inr (mem_product.mpr ⟨offsets_mem (by omega),t _ (by omega)⟩)

theorem pencil_card (i : Site n) (h : ℕ) : (pencil i h).card ≤ 4*(2*h+1) := by
  have s : pencil i h ⊆ (rim h).image (slopeLine i) := by
    intro L hL
    obtain ⟨j,hij,hj,rfl⟩ := pencil_mem.mp hL
    exact mem_image.mpr ⟨stepXY i j,rim_mem ((stepXY_max i j).trans hj),slopeLine_step hij⟩
  apply ((card_le_card s).trans card_image_le).trans
  have t : ({(h:ℤ),-(h:ℤ)} : Finset ℤ).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  unfold rim
  apply (card_union_le _ _).trans
  rw [card_product,card_product]
  apply (Nat.add_le_add (Nat.mul_le_mul t (offsets_card h))
    (Nat.mul_le_mul (offsets_card h) t)).trans
  omega

end
end Heil
