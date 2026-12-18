import Joint
import RateGeoGuard
import RateGeoLoss

namespace Heil.Board
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

def rateLineRoom (n : ℕ) : Prop :=
  ∀ v : Site n,
    (∑ L ∈ lowBuckets v (10^60),
      2*(((L.card:ℝ)*(1001/(1000*(n:ℝ)))+2000*((n:ℝ)^(-1/200:ℝ)))/(3/4))^2000) ≤
      1/10000 ∧
    (∑ L ∈ highPencil v (10^60),
      2*(((L.card:ℝ)*(1001/(1000*(n:ℝ)))+2000*((n:ℝ)^(-1/200:ℝ)))/((1/10^10)/4))^2000) ≤
      1/10000

theorem eventually_rateLineRoom : ∀ᶠ n : ℕ in atTop, rateLineRoom n := by
  filter_upwards [eventually_rate_low_loss,eventually_rate_high_loss] with n a b v
  exact ⟨a v,b v⟩

theorem rate_line_loss {n : ℕ} {c : Board n} {E : (c.Final → ℝ) → ℝ}
    (room : rateLineRoom n) (hH : c.H = 10^60) (hm : c.m = 1001/(1000*(n:ℝ)))
    (hb : c.β = (n:ℝ)^(-1/200:ℝ)) (P : Average c.scan.Reach c.scan.m zeroBook E)
    (v : Site n) :
    E (fun z => if ∃ L ∈ c.scan.tracks, v ∈ L ∧ c.scan.cap L < z.val.total L then
      c.scan.Z v z else 0) ≤ 2/10000 := by
  refine Plan.rate_line_loss (H:=c.H) (d:=c.scan) (v:=v) P c.tiny c.fine rfl (fun _ => rfl)
    (fun L h hv => joint_line (c:=c) v L h hv) ?_ ?_
  · change (∑ L ∈ lowBuckets v c.H,
      2*(((L.card:ℝ)*c.m+2000*c.β)/(3/4))^2000) ≤ 1/10000
    rw [hH,hm,hb]
    exact (room v).1
  · change (∑ L ∈ highPencil v c.H,
      2*(((L.card:ℝ)*c.m+2000*c.β)/(c.δ/4))^2000) ≤ 1/10000
    rw [hH,hm,hb,c.tiny]
    exact (room v).2

end
end Heil.Board
