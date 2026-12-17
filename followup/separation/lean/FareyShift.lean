import FareyCode

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! The number of independent translations drops by a factor of n squared
when the two triples are required to meet. -/

def footprint (c e : Code) (pq : Vec × Vec) :=
  sites pq.1 c ∪ sites pq.2 e

def offsets (c : Code) : Board := {0,first c,last c}

theorem sites_shift {c : Code} {x p : Vec} (hx : x ∈ sites p c) :
    x-p ∈ offsets c := by
  simp only [sites, mem_insert, mem_singleton] at hx
  rcases hx with rfl|rfl|rfl <;> simp [offsets]

theorem offsets_bound (c : Code) : (offsets c).card ≤ 3 := by
  unfold offsets
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ (card_singleton _).le)))

def common (p : Vec × Vec × Vec) := (p.1-p.2.1,p.1-p.2.2)

def loose (n : ℕ) (c e : Code) :=
  (grid n ×ˢ grid n).image (footprint c e)

def tight (n : ℕ) (c e : Code) :=
  (grid n ×ˢ offsets c ×ˢ offsets e).image fun p => footprint c e (common p)

theorem loose_bound (n : ℕ) (c e : Code) :
    (loose n c e).card ≤ n^4 := by
  refine card_image_le.trans ?_
  rw [card_product,grid_card]
  exact le_of_eq (by ring)

theorem tight_bound (n : ℕ) (c e : Code) :
    (tight n c e).card ≤ 9*n^2 := by
  refine card_image_le.trans ?_
  simp only [card_product,grid_card]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul (offsets_bound c) (offsets_bound e))).trans ?_
  exact le_of_eq (by ring)

theorem loose_mem {p q : Vec} {n : ℕ} {c e : Code} (hp : p ∈ grid n) (hq : q ∈ grid n) :
    sites p c ∪ sites q e ∈ loose n c e :=
  mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩

theorem tight_mem {p q x : Vec} {n : ℕ} {c e : Code}
    (hx : x ∈ grid n) (hy : x ∈ sites p c) (hz : x ∈ sites q e) :
    sites p c ∪ sites q e ∈ tight n c e := by
  unfold tight
  refine mem_image.mpr ⟨(x,x-p,x-q),mem_product.mpr
      ⟨hx,mem_product.mpr ⟨sites_shift hy,sites_shift hz⟩⟩,?_⟩
  simp [common,footprint]

end Separation
