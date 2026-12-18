import RiskBoardMixed
import RiskNear
import RiskCut
import RiskFinish
import Joint

namespace Heil.Risk
open Finset Mom Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
variable {n : ℕ} {c : Board n} {E : (c.Final → ℝ) → ℝ}
variable {v i j : Site n}

lemma board_crude (P : Average c.scan.Reach c.scan.m zeroBook E)
    (s : Finset (Site n × Bool)) (hi : Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s)
    (hne : ∀ j ∈ s, j.1 ≠ v) (hc : s.card ≤ 200 * 2) :
    E (fun z => c.scan.Z v z * ∏ j ∈ s, mixed wins pays j z) ≤
      c.scan.m ^ s.card * crudeFactor :=
  rooted P hi hne hc (by norm_num : (0:ℝ) ≤ 5) le_rfl
    (fun z _ _ _ _ ne => Board.joint_coarse z ne _ _)

lemma board_sharp (P : Average c.scan.Reach c.scan.m zeroBook E)
    (s : Finset (Site n × Bool)) (hi : Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s)
    (hne : ∀ j ∈ s, j.1 ≠ v) (hc : s.card ≤ 200 * 2)
    (h : separated (close c.H) v (s.image Prod.fst)) :
    E (fun z => c.scan.Z v z * ∏ j ∈ s, mixed wins pays j z) ≤ c.scan.m ^ s.card * 2 :=
  rooted P hi hne hc (by rw [c.tiny]; norm_num : (0:ℝ) ≤ 4*c.δ) (exp_ok c)
    (fun z _ a _ b ne => Board.joint_fine z ne (root_height h a b ne) _ _)

theorem board_growth (P : Average c.scan.Reach c.scan.m zeroBook E)
    (hm : c.m = 1001/(1000*(n:ℝ))) (hb : c.β = (n:ℝ)^(-1/10:ℝ))
    (hr : c.H ≤ c.R) (ha : ample c.B c.H crudeFactor n) (hs : cutRoom c.H n)
    (v : Site n) :
    E (fun z => if c.scan.β < z.val.q c.scan.m v then c.scan.Z v z else 0) ≤ 1/10000 := by
  refine loss (U:=c.risks v) (v:=v) ha crudeFactor_nonneg hm P.toPositive (c.scan.Zpos v)
    (scan_trials c.scan) (c.scan.small.trans (by norm_num)) (filter_subset _ _)
    (fun _ hp => (mem_filter.mp hp).2) (board_crude P) (board_sharp P) ?_ ?_
  · intro z
    split
    · exact le_rfl
    · exact c.scan.Zpos _ _
  · intro z h
    have hq : c.scan.β < z.val.q c.scan.m v := by
      by_contra hn
      rw [if_neg hn] at h
      exact lt_irrefl _ h
    exact cut hs z.property.1 z.property.2 hm hb
      (fun _ t => Board.low_fees z t) (fun _ t => Board.risk_aim hr t) hq

theorem board_near (P : Average c.scan.Reach c.scan.m zeroBook E)
    (hm : c.m = 1001/(1000*(n:ℝ))) (hr : (c.R:ℝ) ≤ (n:ℝ)^(1/4:ℝ))
    (hs : nearRoom c.B crudeFactor n) (v : Site n) :
    E (fun z => if ∃ r ∈ z.val.used, z.val.hit r ∧ c.scan.near r v
                 then c.scan.Z v z else 0) ≤ 1/10000 := by
  refine near_loss (v:=v) hs crudeFactor_nonneg hm hr P.toPositive (c.scan.Zpos v)
    (scan_trials c.scan).x0 ?_ ?_
  · intro r ne
    have h := board_crude (v:=v) P {(r,true)} (by simp) (by simpa using ne) (by simp)
    simpa [mixed] using h
  · intro z hz
    split at hz
    · rename_i h
      obtain ⟨r,_,b,ne,hb⟩ := h
      refine ⟨r,ne,hb,?_⟩
      rw [if_pos (show ∃ r ∈ z.val.used, z.val.hit r ∧ c.scan.near r v from
        ⟨r,Board.all z r,b,ne,hb⟩)]
      simp [wins,Book.X,b]
    · exact False.elim (lt_irrefl _ hz)

end
end Heil.Risk

