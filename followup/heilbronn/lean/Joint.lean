import Sweep
import GeoTracks

namespace Heil.Board
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {n : ℕ} {i j k v w : Site n} {c : Board n} {z : c.Final}

lemma low_fees (z : c.Final) {v : Site n} {M : Finset (Site n)} (h : M ∈ lowBuckets v c.H) :
    z.val.total M ≤ 3 := by
  have h' : M ∈ c.scan.tracks :=
    mem_biUnion.mpr ⟨v,mem_univ _,mem_union.mpr (Or.inl h)⟩
  apply (z.property.1.track h').trans
  change c.limit M + c.δ ≤ 3
  unfold limit
  split <;> linarith [c.tiny]

lemma offload (z : c.Final) (h : v ≠ w) (O R L : Finset (Site n))
    (sub : ∀ i, i ∈ line v w → z.val.A v O i → z.val.A w R i → i ∈ L) :
    z.val.joint v w O R ≤ (c.δ+c.δ) + z.val.total L := by
  apply le_trans _ (add_le_add (z.property.1.global h) (le_refl (z.val.total L)))
  unfold Book.joint Book.cross Book.total
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have fp := (z.property.1.fees _ hi).1
  by_cases a : z.val.A v O i ∧ z.val.A w R i
  · rw [if_pos a]
    by_cases e : i ∈ line v w
    · rw [if_pos (sub i e a.1 a.2)]
      split <;> linarith
    · rw [if_pos (show c.scan.off v w i ∧ z.val.aim i v ∧ z.val.aim i w from ⟨e,a.1.1,a.2.1⟩)]
      split <;> linarith
  · rw [if_neg a]
    apply add_nonneg <;> split <;> first | exact fp | exact le_rfl

lemma joint_fine (z : c.Final) {v w : Site n} (h : v ≠ w) (high : c.H < height v w)
    (O R : Finset (Site n)) : z.val.joint v w O R ≤ 4*c.δ := by
  have hl : line v w ∈ highPencil v c.H := highPencil_mem.mpr ⟨w,h,high,rfl⟩
  have ht : line v w ∈ c.scan.tracks := mem_biUnion.mpr
    ⟨v,mem_univ _,mem_union.mpr (Or.inr hl)⟩
  have g : z.val.total (line v w) ≤ c.limit (line v w) + c.δ := z.property.1.track ht
  rw [limit, if_pos ⟨v,hl⟩] at g
  apply (offload z h O R (line v w) (fun _ e _ _ => e)).trans
  linarith

lemma low_aim (z : c.Final) (h : v ≠ w) (lo : height v w ≤ c.H) {b : Bool}
    (hb : v ∈ half (line v w) b) (e : i ∈ line v w) (a : z.val.aim i v) :
    i ∈ half (line v w) b := by
  obtain ⟨t,r⟩ := targeted a
  have ne : v ≠ i := fun eq => (before_index.mp t).ne (congrArg index eq.symm)
  have u : share c.H v i := by
    rcases r with r|r
    · exact share_comm.mp r
    · exact False.elim (not_le.mpr r.1 ((geo_height_eq h ne e).symm.trans_le lo))
  rw [geo_same_line h ne e] at hb ⊢
  rw [geo_line_comm v i] at hb ⊢
  exact share_mem (share_comm.mp u) hb

lemma joint_coarse (z : c.Final) {v w : Site n} (h : v ≠ w)
    (O R : Finset (Site n)) : z.val.joint v w O R ≤ 5 := by
  rcases le_or_gt (height v w) c.H with lo|high
  · obtain ⟨b,hb⟩ := half_cover (geo_line_start v w)
    have hr : line v w ∈ lowPencil v c.H := lowPencil_mem.mpr ⟨w,h,lo,rfl⟩
    have ht : half (line v w) b ∈ lowBuckets v c.H := lowBuckets_mem.mpr ⟨_,hr,b,rfl⟩
    apply (offload z h O R (half (line v w) b) (fun _ e a _ => low_aim z h lo hb e a.1)).trans
    linarith [low_fees z ht,c.tiny]
  · exact (joint_fine z h high O R).trans (by linarith [c.tiny])

theorem joint_line (p : Site n) (L : Finset (Site n)) (ht : L ∈ c.scan.tracks) (hp : p ∈ L)
    (u : Site n) (hu : u ∈ L) (w : Site n) (hw : w ∈ L) (ne : u ≠ w) (z : c.Final) :
    z.val.joint u w (if u=p then ∅ else L) (if w=p then ∅ else L) ≤ 4*c.δ := by
  rcases geo_track_at (H:=c.H) ht hp with low|high
  · obtain ⟨M,hm,b,rfl⟩ := lowBuckets_mem.mp low
    obtain ⟨k,hk,hh,rfl⟩ := lowPencil_mem.mp hm
    have eu := half_subset _ _ hu
    have ew := half_subset _ _ hw
    have eq := geo_rebase_line hk eu ew ne
    have lo := (geo_rebase_height hk eu ew ne).symm.trans_le hh
    apply (offload z ne _ _ ∅ ?_).trans
    · simp [Book.total]
      linarith [c.tiny]
    intro i he a r
    have hf := low_aim z ne lo (b:=b) (by rwa [←eq]) he a.1
    rw [←eq] at hf
    by_cases h : u = p
    · have t : w ≠ p := fun g => ne (h.trans g.symm)
      exact False.elim (r.2 (by rwa [if_neg t]))
    · exact False.elim (a.2 (by rwa [if_neg h]))
  · exact joint_fine z ne (geo_high_pair high hu hw ne).1 _ _

end
end Heil.Board
