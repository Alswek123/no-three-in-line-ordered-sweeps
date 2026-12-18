import GeoGuard

namespace Heil.Plan
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
variable {n H : ℕ} {d : Plan (Site n)} {v : Site n} {E : (d.End → ℝ) → ℝ}

def due (d : Plan (Site n)) (v : Site n) (T : Finset (Finset (Site n))) : d.End → ℝ :=
  fun z => if ∃ L ∈ T, v ∈ L ∧ d.cap L < z.val.total L then d.Z v z else 0

lemma due_nonneg (d : Plan (Site n)) (v : Site n) (T : Finset (Finset (Site n))) (z : d.End) :
    0 ≤ d.due v T z := by
  unfold due
  split
  · exact d.Zpos v z
  · exact le_rfl

lemma due_le (d : Plan (Site n)) (v : Site n)
    (tr : d.tracks = univ.biUnion (fun v : Site n => buckets v H)) (z : d.End) :
    d.due v d.tracks z ≤ d.due v (lowBuckets v H) z + d.due v (highPencil v H) z := by
  have low := d.due_nonneg v (lowBuckets v H) z
  have high := d.due_nonneg v (highPencil v H) z
  unfold due
  split
  · rename_i e
    obtain ⟨L,hL,hv,hcap⟩ := e
    rw [tr] at hL
    rcases geo_track_at hL hv with h|h
    · rw [if_pos (show ∃ L ∈ lowBuckets v H, v ∈ L ∧ d.cap L < z.val.total L
        from ⟨L,h,hv,hcap⟩)]
      exact le_add_of_nonneg_right high
    · rw [if_pos (show ∃ L ∈ highPencil v H, v ∈ L ∧ d.cap L < z.val.total L
        from ⟨L,h,hv,hcap⟩)]
      exact le_add_of_nonneg_left low
  · exact add_nonneg low high

theorem line_loss (P : Average d.Reach d.m zeroBook E)
    (hd : d.δ = 1/10^10) (hb : d.β ≤ d.δ/4)
    (tr : d.tracks = univ.biUnion (fun v : Site n => buckets v H))
    (lim : ∀ L, d.cap L = if ∃ v, L ∈ highPencil v H then d.δ else 2)
    (cp : ∀ L ∈ d.tracks, v ∈ L → d.LineJoint v L)
    (low : (∑ L ∈ lowBuckets v H,
      2*(((L.card:ℝ)*d.m+2000*d.β)/(3/4))^2000) ≤ 1/10000)
    (high : (∑ L ∈ highPencil v H,
      2*(((L.card:ℝ)*d.m+80*d.β)/(d.δ/4))^80) ≤ 1/10000) :
    E (d.due v d.tracks) ≤ 2/10000 := by
  apply (P.mono (d.due_le v tr)).trans
  rw [P.add,show (2/10000:ℝ) = 1/10000+1/10000 by norm_num]
  apply add_le_add
  · apply le_trans _ low
    refine trackFee_union P _ ?_
    intro L hL
    have hl : L ∈ d.tracks := by
      rw [tr]
      exact mem_biUnion.mpr ⟨v,mem_univ _,mem_union.mpr (Or.inl hL)⟩
    have hc : d.cap L = 2 := by
      rw [lim,if_neg]
      rintro ⟨u,hu⟩
      exact geo_ne_tracks hu v hL
    have t : 3/4 ≤ 1 - Real.exp (-d.cap L) - d.β := by
      rw [hc]
      exact low_trigger hd hb
    simpa only [Nat.cast_ofNat] using trackFee_bound P hd (cp _ hl)
      (by norm_num : (0:ℝ) < 3/4) (by norm_num : (2000:ℕ) ≤ 2000) t
  · apply le_trans _ high
    refine trackFee_union P _ ?_
    intro L hL
    have hl : L ∈ d.tracks := by
      rw [tr]
      exact mem_biUnion.mpr ⟨v,mem_univ _,mem_union.mpr (Or.inr hL)⟩
    have hc : d.cap L = d.δ := by
      rw [lim,if_pos (show ∃ u, L ∈ highPencil u H from ⟨v,hL⟩)]
    have t : d.δ/4 ≤ 1 - Real.exp (-d.cap L) - d.β := by
      rw [hc]
      exact high_trigger hd hb
    simpa only [Nat.cast_ofNat] using trackFee_bound P hd (cp _ hl)
      (by rw [hd]; positivity : (0:ℝ) < d.δ/4) (by norm_num : (80:ℕ) ≤ 2000) t

end
end Heil.Plan
