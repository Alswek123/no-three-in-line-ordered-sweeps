import RiskBoard

namespace Heil.Risk
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {n : ℕ} {c : Board n} {E : (c.Final → ℝ) → ℝ}

def room (B H n : ℕ) : Prop := ample B H crudeFactor n ∧ cutRoom H n ∧ nearRoom B crudeFactor n

theorem eventually_room (B H : ℕ) : ∀ᶠ n : ℕ in atTop, room B H n :=
  (eventually_ample B H crudeFactor).and
    ((eventually_cutRoom H).and (eventually_nearRoom B crudeFactor))

theorem board_finish (P : Average c.scan.Reach c.scan.m zeroBook E) (hn : 0 < n)
    (hm : c.m = 1001/(1000*(n:ℝ))) (hb : c.β = (n:ℝ)^(-1/10:ℝ))
    (hr : c.H ≤ c.R) (hu : (c.R:ℝ) ≤ (n:ℝ)^(1/4:ℝ)) (hs : room c.B c.H n)
    (lines : ∀ v, E (fun z => if ∃ L ∈ c.scan.tracks, v ∈ L ∧ c.scan.cap L < z.val.total L
                  then c.scan.Z v z else 0) ≤ 2/10000)
    (cross : ∀ v, E (fun z => if ∃ a b, a ≠ b ∧ c.scan.δ < z.val.cross c.scan a b
                  then c.scan.Z v z else 0) ≤ 1/10000) :
    ∃ z : c.Final, n ≤ (univ.filter (fun i => z.val.hit i)).card :=
  finish (d:=c.scan) P hn hm (board_growth P hm hb hr hs.1 hs.2.1)
    (board_near P hm hu hs.2.2) lines cross

end
end Heil.Risk
