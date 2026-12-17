import FareyLarge

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! Removing triples whose two heights have unusually small product. -/

def smallBlock (n H R : ℕ) : Finset Board :=
  ((grid n) ×ˢ (box H) ×ˢ (box R) ×ˢ Ico 1 (n/(H*R)+1)).image
    fun p => sites p.1 ⟨p.2.1,p.2.2.1,p.2.2.2⟩

theorem smallBlock_bound (n H R : ℕ) :
    (smallBlock n H R).card ≤ 256*(H*R)*n^3 := by
  unfold smallBlock
  refine card_image_le.trans ?_
  rw [card_product,card_product,card_product,grid_card,box_card,box_card,Nat.card_Ico,
      Nat.add_sub_cancel]
  calc
    _ = (256*(H*R)*n^2)*(n/(H*R)*(H*R)) := by ring
    _ ≤ (256*(H*R)*n^2)*n := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = _ := by ring

def lowMenu (L Y : ℕ) : Finset (ℕ × ℕ) :=
   (range L ×ˢ range L).filter fun p => 2^p.1 * 2^p.2 ≤ Y

def small (n L Y : ℕ) : Finset Board :=
  ((lowMenu L Y).biUnion fun p => smallBlock n (2^p.1) (2^p.2)).filter fun b => b.card = 3

theorem small_size {n L Y : ℕ} {b : Board} (h : b ∈ small n L Y) :
    b.card = 3 := (mem_filter.mp h).2

theorem small_bound (n L Y : ℕ) :
    (small n L Y).card ≤ 256*Y*L^2*n^3 := by
  have v : (lowMenu L Y).card ≤ L^2 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product,card_range,sq]
  unfold small
  refine (card_filter_le _ _).trans ?_
  refine (card_biUnion_le_card_mul _ _ (256*Y*n^3) ?_).trans ?_
  · intro p hp
    exact (smallBlock_bound _ _ _).trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (mem_filter.mp hp).2))
  · exact (Nat.mul_le_mul_right _ v).trans_eq (by ring)

theorem small_cover {n L Y : ℕ} (hn : n < 2^L) {p : Vec} {c : Code}
    (hp : p ∈ grid n) (gc : Good n c) (hh : height c.v * height c.u ≤ Y)
    (z : (sites p c).card = 3) :
    sites p c ∈ small n L Y := by
  obtain ⟨i,hi,vi,wi⟩ := bin gc.2.2.1 (lt_of_le_of_lt gc.heights.1 hn)
  obtain ⟨j,hj,vj,wj⟩ := bin gc.2.2.2.1 (lt_of_le_of_lt gc.heights.2 hn)
  have v := Nat.mul_le_mul vi vj
  refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨(i,j),mem_filter.mpr
    ⟨mem_product.mpr ⟨hi,hj⟩,v.trans hh⟩,?_⟩,z⟩
  change sites p c ∈ smallBlock n (2^i) (2^j)
  unfold smallBlock
  refine mem_image.mpr ⟨(p,c.v,c.u,c.k),?_,rfl⟩
  simp only [mem_product,box_iff,mem_Ico]
  have r : c.k ≤ n/(2^i*2^j) := (Nat.le_div_iff_mul_le (by positivity)).mpr
    ((Nat.mul_le_mul_left _ v).trans gc.2.2.2.2.2)
  refine ⟨hp,?_,?_,gc.2.2.2.2.1,Nat.lt_succ_of_le r⟩
  · unfold height at wi
    omega
  · unfold height at wj
    omega

def Wide (n Y : ℕ) (S : Board) : Prop :=
  ∀ p c, Good n c → sites p c ⊆ S → (sites p c).card = 3 →
    Y < height c.v * height c.u

def widen (n L Y : ℕ) (S : Board) := S \ deletions (small n L Y) S

theorem wide_delete {n L Y : ℕ} (hn : n < 2^L) {S : Board} (hg : S ⊆ grid n) :
    Wide n Y (widen n L Y S) := by
  intro p c gc a b
  have d : sites p c ⊆ S := a.trans sdiff_subset
  by_contra! h
  have z := small_cover hn (hg (d (by simp [sites]))) gc h b
  have w : witness (sites p c) ∈ deletions (small n L Y) S :=
     mem_image.mpr ⟨_,mem_filter.mpr ⟨z,d⟩,rfl⟩
  exact (mem_sdiff.mp (a (witness_mem (by omega)))).2 w

end Separation
