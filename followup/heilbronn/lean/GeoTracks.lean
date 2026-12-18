import GeoBucket

namespace Heil
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {n H : ℕ} {i j k l v : Site n} {L M : Finset (Site n)}

theorem geo_rebase_height (hj : i ≠ j) (hk : k ∈ line i j) (hl : l ∈ line i j)
    (hne : k ≠ l) : height i j = height k l := by
  by_cases e : i = k
  · subst k
    exact geo_height_eq hj hne hl
  · have t := (geo_same_line hj e hk).trans (geo_line_comm i k)
    rw [t] at hl
    exact ((geo_height_eq hj e hk).trans (geo_height_comm i k)).trans
      (geo_height_eq (Ne.symm e) hne hl)

theorem geo_low_transfer (h : L ∈ lowPencil v H) (hi : i ∈ L) : L ∈ lowPencil i H := by
  by_cases e : v = i
  · exact e ▸ h
  obtain ⟨j,hvj,hh,rfl⟩ := lowPencil_mem.mp h
  have t := (geo_same_line hvj e hi).trans (geo_line_comm v i)
  have u := (geo_height_eq hvj e hi).trans (geo_height_comm v i)
  exact lowPencil_mem.mpr ⟨v,Ne.symm e,u.symm.trans_le hh,t.symm⟩

theorem geo_high_transfer (h : L ∈ highPencil v H) (hi : i ∈ L) : L ∈ highPencil i H := by
  by_cases e : v = i
  · exact e ▸ h
  obtain ⟨j,hvj,hh,rfl⟩ := highPencil_mem.mp h
  have t := (geo_same_line hvj e hi).trans (geo_line_comm v i)
  have u := (geo_height_eq hvj e hi).trans (geo_height_comm v i)
  exact highPencil_mem.mpr ⟨v,Ne.symm e,hh.trans_eq u,t.symm⟩

theorem geo_bucket_transfer (h : M ∈ lowBuckets v H) (hi : i ∈ M) : M ∈ lowBuckets i H := by
  obtain ⟨L,hL,b,rfl⟩ := lowBuckets_mem.mp h
  exact lowBuckets_mem.mpr ⟨L,geo_low_transfer hL (half_subset _ _ hi),b,rfl⟩

theorem geo_low_share (h : M ∈ lowBuckets v H) (hi : i ∈ M) (hj : j ∈ M) (he : i ≠ j) :
    share H i j := by
  obtain ⟨L,hL,b,rfl⟩ := lowBuckets_mem.mp h
  obtain ⟨k,hvk,hh,rfl⟩ := lowPencil_mem.mp hL
  have hi' := half_subset _ _ hi
  have hj' := half_subset _ _ hj
  have eq := geo_rebase_line hvk hi' hj' he
  exact ⟨(geo_rebase_height hvk hi' hj' he).symm.trans_le hh,
    ⟨b,by rw [←eq]; exact hi,by rw [←eq]; exact hj⟩⟩

theorem geo_high_pair (h : L ∈ highPencil v H) (hi : i ∈ L) (hj : j ∈ L) (he : i ≠ j) :
    H < height i j ∧ line i j = L := by
  obtain ⟨k,hvk,hh,rfl⟩ := highPencil_mem.mp h
  exact ⟨hh.trans_eq (geo_rebase_height hvk hi hj he),(geo_rebase_line hvk hi hj he).symm⟩

theorem geo_ne_tracks (h : L ∈ highPencil v H) (i : Site n) : L ∉ lowBuckets i H := by
  intro hl
  obtain ⟨k,hvk,hh,rfl⟩ := highPencil_mem.mp h
  exact not_le.mpr hh (geo_low_share hl (geo_line_start v k) (geo_line_end v k) hvk).1

theorem geo_track_at (h : L ∈ univ.biUnion (fun v : Site n => buckets v H))
    (hi : i ∈ L) : L ∈ lowBuckets i H ∨ L ∈ highPencil i H := by
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
  exact (mem_union.mp hv).imp (fun h => geo_bucket_transfer h hi) (fun h => geo_high_transfer h hi)

end
end Heil
