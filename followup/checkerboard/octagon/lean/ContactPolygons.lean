import ContactCount
import ContactLimit
import OctagonPeaks

open Filter Topology
namespace ContactBoard
noncomputable section
open Board CheckSquare Prellberg

variable {u : Profile} {r : Root}

theorem masked (hu : u.Exact r) (h : reaches (O (alpha r)) 2) :
    reaches (M u (alpha r)) 2 := by
  unfold reaches at h
  apply tendsto_order.mpr
  refine ⟨?_,majorant (fun m => (m_le _ _ _).trans
    ((O_le_F _ _).trans (rowBound m)))⟩
  intro a ha
  let δ := (2-a)/2
  have d : 0 < δ := by unfold δ;linarith only [ha]
  have v := tendsto_one_div_atTop_nhds_zero_nat
  have f := h.sub (v.const_mul 432)
  have g := (((tendsto_const_nhds (x:=(2:ℝ))).sub h).add
    (v.const_mul 4)).const_mul 768000
  have t : a+δ < 2 - 432*0 := by unfold δ;linarith only [ha]
  have t' : 768000*(2-2+4*0) < δ^2 := by simpa using pow_pos d 2
  filter_upwards [f.eventually_const_lt t, g.eventually_lt_const t',eventually_ge_atTop 1]
    with m l c hm
  have hp : 0 < (m:ℝ) := by positivity
  change a+δ < (O (alpha r) m:ℝ)/m-432*(1/(m:ℝ)) at l
  change 768000*(2-(O (alpha r) m:ℝ)/m+4*(1/(m:ℝ))) < δ^2 at c
  have p : 768000*m*(2*(m:ℝ)-O (alpha r) m+4) < (δ*m)^2 := by
    field_simp at c
    rw [div_lt_iff₀ hp] at c
    linarith only [mul_lt_mul_of_pos_right c hp]
  have eq := (compare hu hm).trans_lt p
  change a < (M u (alpha r) m:ℝ)/m
  rw [lt_div_iff₀ hp]
  refine lt_of_not_ge ?_
  intro H
  field_simp at l
  rw [lt_div_iff₀ hp] at l
  have y : δ*m ≤ max 0 ((O (alpha r) m:ℝ)-M u (alpha r) m-432) :=
    le_trans (by linarith only [H,l]) (le_max_right _ _)
  exact (not_le.mpr eq) (pow_le_pow_left₀ (by positivity) y 2)

/-- The fixed real polygons are sampled at the centres of an m by m grid.
All collinear triples are forbidden and both lattice colours are allowed. -/
theorem polygon_equivalence (hu : u.Exact r) :
    conjectureTwo ↔ reaches (M u (alpha r)) 2 := by
  rw [(CheckSquare.equivalence _ (root_order r)).1]
  refine ⟨masked hu,fun h => ?_⟩
  apply tendsto_order.mpr
  refine ⟨?_,majorant (fun m => (O_le_F _ _).trans (rowBound m))⟩
  intro a ha
  filter_upwards [h.eventually_const_lt ha] with m l
  exact l.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr (m_le _ _ _))
    (Nat.cast_nonneg m))

theorem polygon_peaks (hu : u.Exact r) :
    peaks D (alpha r) ↔ peaks (M u (alpha r)) 2 := by
  rw [subsequence _ (root_order r)]
  refine ⟨?_,?_⟩
  · intro h a ha N
    let δ := (2-a)/3
    have d : 0 < δ := by unfold δ; linarith
    let η := min δ (δ^2/1536000)
    have he : 0 < η := lt_min d (by positivity)
    obtain ⟨K,hK⟩ := exists_nat_gt (432/η)
    rw [div_lt_iff₀ he] at hK
    obtain ⟨m,hm,ho⟩ := h (2-η) (sub_lt_self _ he) (K+N+1)
    have b : 1 ≤ m := by omega
    have hp : 0 < (m:ℝ) := by positivity
    have k : 432 < (m:ℝ)*η := hK.trans_le (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (show K ≤ m by omega)) he.le)
    have i : η ≤ δ := min_le_left _ _
    have j : η ≤ δ^2/1536000 := min_le_right _ _
    have l : (a+δ)*m < (O (alpha r) m:ℝ)-432 := by
      have e : a+3*δ=2 := by unfold δ;ring
      linarith only [ho,k,congrArg (fun t : ℝ => t*m) e,mul_le_mul_of_nonneg_right i hp.le]
    have p : 768000*m*(2*(m:ℝ)-O (alpha r) m+4) < (δ*m)^2 := by
      have w : 768000*(2*(m:ℝ)-O (alpha r) m+4) < δ^2*m := by
        linarith only [ho,k,mul_le_mul_of_nonneg_right j hp.le]
      linarith only [mul_lt_mul_of_pos_left w hp]
    have eq := (compare hu b).trans_lt p
    refine ⟨m,by omega,lt_of_not_ge ?_⟩
    intro H
    have y : δ*m ≤ max 0 ((O (alpha r) m:ℝ)-M u (alpha r) m-432) :=
      le_trans (by linarith only [H,l]) (le_max_right _ _)
    exact (not_le.mpr eq) (pow_le_pow_left₀ (by positivity) y 2)
  intro h a ha N
  obtain ⟨m,hm,d⟩ := h a ha N
  exact ⟨m,hm,d.trans_le (Nat.cast_le.mpr (m_le _ _ _))⟩

theorem polygons :
    ∃ (r : Root) (u : Profile), u.Exact r ∧ middleRoot (alpha r) ∧
      (conjectureTwo ↔ reaches (M u (alpha r)) 2) ∧
      (peaks D (alpha r) ↔ peaks (M u (alpha r)) 2) := by
  obtain ⟨r⟩ := rootExists
  obtain ⟨u,h,_⟩ := profile_attain r
  exact ⟨r,u,h,root_order r,polygon_equivalence h,polygon_peaks h⟩

#print axioms ContactBoard.polygon_equivalence
#print axioms ContactBoard.polygon_peaks
#print axioms ContactBoard.polygons
end
end ContactBoard
