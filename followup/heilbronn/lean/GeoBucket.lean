import GeoTail

namespace Heil
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n H : ℕ} {i j v k : Site n} {L M : Finset (Site n)} {b c : Bool}

def firstHalf (L : Finset (Site n)) : Finset (Site n) :=
  Classical.choose (exists_subset_card_eq (s:=L) (Nat.div_le_self L.card 2))

theorem firstHalf_spec (L : Finset (Site n)) :
    firstHalf L ⊆ L ∧ (firstHalf L).card = L.card / 2 :=
  Classical.choose_spec (exists_subset_card_eq (s:=L) (Nat.div_le_self L.card 2))

def half (L : Finset (Site n)) (b : Bool) := if b then firstHalf L else L \ firstHalf L

theorem half_subset (L : Finset (Site n)) (b : Bool) : half L b ⊆ L := by
  cases b
  · exact sdiff_subset
  · exact (firstHalf_spec L).1

theorem half_card (hL : L.card ≤ n) (b : Bool) : (half L b).card ≤ n/2+1 := by
  obtain ⟨hs,hc⟩ := firstHalf_spec L
  cases b
  · change (L \ firstHalf L).card ≤ _
    rw [card_sdiff hs,hc]
    omega
  · change (firstHalf L).card ≤ _
    omega

theorem half_cover (hi : i ∈ L) : ∃ b, i ∈ half L b := by
  by_cases h : i ∈ firstHalf L
  · exact ⟨true,h⟩
  · exact ⟨false,mem_sdiff.mpr ⟨hi,h⟩⟩

theorem half_unique (hb : i ∈ half L b) (hc : i ∈ half L c) : b = c := by
  cases b <;> cases c
  · rfl
  · exact False.elim ((mem_sdiff.mp hb).2 hc)
  · exact False.elim ((mem_sdiff.mp hc).2 hb)
  · rfl

theorem half_three (hi : i ∈ L) (hj : j ∈ L) (hk : k ∈ L) :
    (∃ b, i ∈ half L b ∧ j ∈ half L b) ∨
    (∃ b, i ∈ half L b ∧ k ∈ half L b) ∨
    (∃ b, j ∈ half L b ∧ k ∈ half L b) := by
  obtain ⟨x,hx⟩ := half_cover hi
  obtain ⟨y,hy⟩ := half_cover hj
  obtain ⟨z,hz⟩ := half_cover hk
  have eq : x = y ∨ x = z ∨ y = z := by cases x <;> cases y <;> cases z <;> simp
  rcases eq with rfl|rfl|rfl
  · exact Or.inl ⟨_,hx,hy⟩
  · exact Or.inr (Or.inl ⟨_,hx,hz⟩)
  · exact Or.inr (Or.inr ⟨_,hy,hz⟩)

def share (H : ℕ) (i v : Site n) :=
  height i v ≤ H ∧ ∃ b, i ∈ half (line i v) b ∧ v ∈ half (line i v) b

theorem share_comm : share H i v ↔ share H v i := by
  unfold share
  rw [geo_height_comm i v,geo_line_comm i v]
  simp only [and_comm]

theorem share_mem (hs : share H i v) (hv : v ∈ half (line i v) b) :
    i ∈ half (line i v) b := by
  obtain ⟨c,hi,hc⟩ := hs.2
  exact half_unique hc hv ▸ hi

theorem share_three (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hk : k ∈ line i j)
    (h : height i j ≤ H) : share H i j ∨ share H i k ∨ share H j k := by
  have h' : k ∈ line j i := by rw [geo_line_comm]; exact hk
  rcases half_three (geo_line_start i j) (geo_line_end i j) hk with a|a|a
  · exact Or.inl ⟨h,a⟩
  · right; left
    unfold share
    rw [←geo_height_eq hij hik hk,←geo_same_line hij hik hk]
    exact ⟨h,a⟩
  · right; right
    unfold share
    rw [←geo_height_eq hij.symm hjk h',←geo_same_line hij.symm hjk h',
      geo_height_comm j i,geo_line_comm j i]
    exact ⟨h,a⟩

/-- Both halves of each low line in the pencil through v. -/
def lowBuckets (v : Site n) (H : ℕ) :=
  (lowPencil v H ×ˢ (univ : Finset Bool)).image (fun p => half p.1 p.2)

theorem lowBuckets_mem : M ∈ lowBuckets v H ↔ ∃ L ∈ lowPencil v H, ∃ b, half L b = M := by
  simp [lowBuckets]

theorem lowBuckets_card (v : Site n) (H : ℕ) :
    (lowBuckets v H).card ≤ (2*H+1)^2*2 := by
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul (lowPencil_card _ _) (by simp)

theorem lowBuckets_size (hM : M ∈ lowBuckets v H) : M.card ≤ n/2+1 := by
  obtain ⟨L,hL,b,rfl⟩ := lowBuckets_mem.mp hM
  obtain ⟨j,hvj,_,rfl⟩ := lowPencil_mem.mp hL
  exact half_card (line_card hvj) b

theorem share_bucket (hiv : i ≠ v) (hs : share H i v) :
    ∃ M ∈ lowBuckets v H, i ∈ M ∧ v ∈ M := by
  obtain ⟨h,b,hi,hv⟩ := hs
  have e : line i v ∈ lowPencil v H :=
    lowPencil_mem.mpr ⟨i,hiv.symm,(geo_height_comm v i).trans_le h,geo_line_comm v i⟩
  exact ⟨_,lowBuckets_mem.mpr ⟨_,e,b,rfl⟩,hi,hv⟩

theorem highPencil_card (v : Site n) (H : ℕ) : (highPencil v H).card ≤ n*n := by
  have sub : highPencil v H ⊆ univ.image (line v) := by
    intro L hL
    obtain ⟨j,_,_,rfl⟩ := highPencil_mem.mp hL
    exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
  exact ((card_le_card sub).trans card_image_le).trans (by simp [Site])

def buckets (v : Site n) (H : ℕ) := lowBuckets v H ∪ highPencil v H

theorem buckets_card (v : Site n) (H : ℕ) : (buckets v H).card ≤ (2*H+1)^2*2+n*n :=
  (card_union_le _ _).trans (Nat.add_le_add (lowBuckets_card _ _) (highPencil_card _ _))

end
end Heil

