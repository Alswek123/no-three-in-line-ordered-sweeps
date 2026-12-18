import MomSize
import Joint

namespace Heil.Mom
open Filter Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ} {c : Board n} {E : (c.Final → ℝ) → ℝ}

/-- A uniform upper bound on the tilted mass lost to the global stop. -/
theorem board_cross (P : Average c.scan.Reach c.scan.m zeroBook E)
    (hm : c.m = 1001 / (1000 * (n:ℝ))) (hb : c.β = (n:ℝ)^(-1/10:ℝ))
    (hr : c.R = ⌊(n:ℝ)^(1/6:ℝ)⌋₊)
    (hs : required c.B c.H (1/10^10) ≤ n)
    (v : Site n) :
    E (fun z => if ∃ a b, a ≠ b ∧ c.scan.δ < z.val.cross c.scan a b
      then c.scan.Z v z else 0) ≤ 1/10000 := by
  have hn : 0 < n := Nat.zero_lt_of_lt v.1.isLt
  have np : (0:ℝ) < n := by positivity
  have scale : Scale n c.R ((n:ℝ)^(1/30:ℝ)) c.β := by
    rw [hr, hb]
    exact natural_scale hn
  have mn : c.scan.m * n ≤ 2 := by
    change c.m * n ≤ 2
    rw [hm,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith
  have hsize : required c.B c.H c.δ ≤ n := by rwa [c.tiny]
  have small : haltCost n c.B c.H c.R 60 c.scan.m c.scan.β c.scan.δ ≤ 1 / (10000 * n) :=
    scale.loss c.pos.le (c.pos.le.trans c.start) mn (by change 0 < c.δ; rw [c.tiny]; norm_num) hsize
  have aims (z : c.Final) (i u : Site n) (h : z.val.aim i u) :
      height u i ≤ c.H ∨ ∃ r ∈ Risk.wit c.B c.R u i, z.val.hit r := by
    rcases (Board.targeted h).2 with ha|⟨_,r,hr',_,he⟩
    · exact Or.inl (share_comm.mp ha).1
    · exact Or.inr ⟨r,hr',he⟩
  apply le_of_mul_le_mul_left _ c.scan.pos
  rw [← P.scale]
  refine le_trans ?_ (show 1 / (10000 * (n:ℝ)) ≤ c.scan.m * (1/10000) from ?_)
  · refine le_trans (stop_finite (d:=c.scan) P mn scale.rlo (fun _ _ _ h => h)
      aims (fun z _ _ ne => Board.joint_coarse z ne _ _) 60 ?_ ?_) small
    · intro z
      split
      · rw [Plan.Z, mul_div_cancel₀ _ c.scan.pos.ne']
        exact (z.property.1.qcap v).trans (by linarith [c.scan.small])
      · rw [mul_zero]
        exact zero_le_one
    · intro z h
      split at h
      · assumption
      · simp at h
  · change _ ≤ c.m * _
    rw [hm, div_le_iff₀ (by positivity)]
    field_simp
    rw [le_div_iff₀ (by positivity)]
    linarith

end
end Heil.Mom
