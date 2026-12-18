import GeoDebit
import GeoTracks
import GeoLoss

namespace Heil.Plan
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {n H K : ℕ} {d : Plan (Site n)} {v : Site n} {L : Finset (Site n)}
    {E : (d.End → ℝ) → ℝ}

lemma low_trigger (hd : d.δ = 1/10^10) (hb : d.β ≤ d.δ/4) :
    3/4 ≤ 1 - Real.exp (-2) - d.β := by
  have h : (5:ℝ) ≤ Real.exp 2 := by
    have a := Real.add_one_le_exp (1/2:ℝ)
    have b := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ) + 1) a 4
    rw [←Real.exp_nat_mul,show (↑(4:ℕ):ℝ)*(1/2) = 2 by norm_num] at b
    exact le_trans (by norm_num) b
  have g : Real.exp (-2) ≤ 1/5 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) h
  linarith only [hd,hb,g]

lemma high_trigger (hd : d.δ = 1/10^10) (hb : d.β ≤ d.δ/4) :
    d.δ/4 ≤ 1 - Real.exp (-d.δ) - d.β := by
  have h : Real.exp (-d.δ) ≤ 1/(d.δ+1) := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by linarith only [hd]) (Real.add_one_le_exp d.δ)
  apply le_trans _ (sub_le_sub_left h 1 |> fun a => sub_le_sub_right a _)
  rw [hd] at hb ⊢
  linarith only [hb]

def trackFee (d : Plan (Site n)) (L : Finset (Site n)) (v : Site n) (z : d.End) :=
  if v ∈ L ∧ d.cap L < z.val.total L then d.Z v z else 0

theorem trackFee_bound (P : Average d.Reach d.m zeroBook E) (hd : d.δ = 1/10^10)
    (cap : v ∈ L → d.LineJoint v L)
    {θ : ℝ} (ht : 0 < θ) (hk : K ≤ 2000) (t : θ ≤ 1 - Real.exp (-d.cap L) - d.β) :
    E (d.trackFee L v) ≤ 2*(((L.card:ℝ)*d.m+(K:ℝ)*d.β)/θ)^K := by
  unfold trackFee
  by_cases hv : v ∈ L
  · simpa only [trackFee,hv,true_and] using debit_loss P hd hv (cap hv) ht hk t
  · have hm := d.pos
    have hb := d.pos.le.trans d.start
    simp only [trackFee,hv,false_and,if_false,P.toPositive.zero]
    positivity

lemma trackFee_union (P : Average d.Reach d.m zeroBook E)
    (T : Finset (Finset (Site n))) {f : Finset (Site n) → ℝ}
    (each : ∀ L ∈ T, E (d.trackFee L v) ≤ f L) :
    E (fun z => if ∃ L ∈ T, v ∈ L ∧ d.cap L < z.val.total L then d.Z v z else 0) ≤
    ∑ L ∈ T, f L := by
  refine P.toPositive.union (d.Zpos v) T
    (fun L z => v ∈ L ∧ d.cap L < z.val.total L) ?_ ?_ ?_
  · intro z
    split
    · exact le_rfl
    · exact d.Zpos _ z
  · intro z hz
    split at hz
    · assumption
    · exact False.elim ((lt_irrefl _) hz)
  · intro L hL
    apply le_trans _ (each L hL)
    apply P.mono
    intro z
    unfold trackFee
    split <;> rename_i h <;> simp [h]
end
end Heil.Plan
