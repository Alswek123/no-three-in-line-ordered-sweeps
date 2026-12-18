import RateRiskDegree
import RateRisk
import RateLoss
import RateCut
import RateMixed

namespace Heil.Rate
open Finset Filter Mom
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {n : ℕ} {i v : Site n} {c : Board n} {z : c.Final}

def pool (c : Board n) (v : Site n) :=
  (badPairs c.B v).filter fun p => area p.1 p.2 v = 0 ∨
    c.R < height v p.1 ∧ c.R < height v p.2 ∧ c.R < height p.1 p.2

lemma cover (ha : z.val.aim i v) :
    share c.H i v ∨ ∃ r, (r,i) ∈ pool c v ∧ z.val.hit r := by
  obtain ⟨iv,h⟩ := Board.targeted ha
  rcases h with a|⟨_,r,w,ri,x⟩
  · exact Or.inl a
  obtain ⟨_,_,small,e⟩ := (mem_filter.mp w).2
  have ar : area r i v = -area i r v := by unfold area; ring
  refine Or.inr ⟨r,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ri,iv,?_⟩,?_⟩,x⟩
  · simpa [ar] using small
  · change area r i v = 0 ∨ c.R < height v r ∧ c.R < height v i ∧ c.R < height r i
    rcases e with e|e
    · exact Or.inl (by simp [ar,e])
    · rw [geo_height_comm r i]
      exact Or.inr ⟨e.2.1,e.1,e.2.2⟩

lemma pool_degree (v : Site n) (h : c.B ≤ c.R) : degree (pool c v) :=
  RateRisk.degree_of (v:=v) h (filter_subset _ _) fun _ hp =>
    (mem_filter.mp hp).2.imp_right fun g => ⟨g.1,g.2.1⟩

def room (B H n : ℕ) : Prop :=
  (∀ v : Site n, (1001 / (1000 * (n:ℝ)))^2 *
    ((badPairs B v).card : ℝ) ≤ 9875/10000 * Real.log n) ∧
  100000000*(crudeFactor+1)*(Risk.allowance 2 H 3000 + 1) ≤ Real.log n

theorem eventually_room (H : ℕ) :
    ∀ᶠ n : ℕ in atTop, room ⌊Real.log n/8⌋₊ H n := by
  have log : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [RateRisk.eventually_badPairs, eventually_gt_atTop (0:ℕ),
    log.eventually (eventually_ge_atTop (100000000*(crudeFactor+1)*
      (Risk.allowance 2 H 3000 + 1)))] with n h hn t
  exact ⟨h _ (Nat.floor_le (div_nonneg
    (Real.log_nonneg (by exact_mod_cast hn)) (by norm_num))),t⟩
theorem growth {E : (c.Final → ℝ) → ℝ} (P : Average c.scan.Reach c.scan.m zeroBook E)
    (hm : c.m = 1001/(1000*(n:ℝ))) (hb : c.β = (n:ℝ)^(-1/200:ℝ))
    (hr : c.H ≤ c.R) (hbr : c.B ≤ c.R) (ha : room c.B c.H n) (hs : cutRoom c.H n)
    (v : Site n) :
    E (fun z => if c.scan.β < z.val.q c.scan.m v then c.scan.Z v z else 0) ≤ 1/10000 := by
  refine loss (U:=pool c v) (v:=v) (pool_degree v hbr) ha crudeFactor_nonneg hm P.toPositive (c.scan.Zpos v)
    (scan_trials c.scan) (c.scan.small.trans (by norm_num)) (filter_subset _ _)
    (fun _ hp => (mem_filter.mp hp).2.imp_right fun g => hr.trans_lt g.2.2) (board_crude P) (board_sharp P) ?_ ?_
  · intro z
    split
    · exact le_rfl
    · exact c.scan.Zpos _ _
  · intro z h
    have hq : c.scan.β < z.val.q c.scan.m v := by
      by_contra hn
      rw [if_neg hn] at h
      exact lt_irrefl _ h
    have hc : c.β ≤ 1/2000 := by linarith [c.tiny,c.fine]
    exact cut hc hs z.property.1 z.property.2 hm hb
      (fun _ t => Board.low_fees z t) (fun _ t => cover t) hq

end
end Heil.Rate
