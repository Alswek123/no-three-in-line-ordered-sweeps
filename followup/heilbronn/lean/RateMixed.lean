import RiskBoard
import RiskLoss
import Sweep

namespace Heil.Rate
open Risk
open Finset Mom
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {n : ℕ} {c : Board n} {E : (c.Final → ℝ) → ℝ}
variable {v i j : Site n} {S : Finset (Site n × Bool)}

def crudeFactor := Real.exp ((6001:ℝ)^2 * 5)

lemma crudeFactor_nonneg : 0 ≤ crudeFactor := (Real.exp_pos _).le

lemma exp_ok (c : Board n) : Real.exp ((6001:ℝ)^2 * (4*c.δ)) ≤ 2 := by
  have a := Real.add_one_le_exp (-((6001:ℝ)^2 * (4*c.δ)))
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at a
  have e := c.tiny
  rw [e] at a ⊢
  linarith only [a]

theorem rooted (P : Average c.scan.Reach c.scan.m zeroBook E) {r C : ℝ}
    (hi : Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑S)
    (hne : ∀ j ∈ S, j.1 ≠ v)
    (hc : S.card ≤ 3000 * 2)
    (hr : 0 ≤ r) (hC : Real.exp ((6001:ℝ)^2 * r) ≤ C)
    (cap : ∀ z : c.Final, ∀ i ∈ insert v (S.image Prod.fst),
      ∀ j ∈ insert v (S.image Prod.fst), i ≠ j → z.val.joint i j ∅ ∅ ≤ r) :
    E (fun z => c.scan.Z v z * ∏ j ∈ S, mixed wins pays j z) ≤ c.scan.m ^ S.card * C := by
  have hcap : Real.exp (((6001:ℕ):ℝ)^2 * r) ≤ C := by simpa only [Nat.cast_ofNat] using hC
  have hinj := Plan.extra_inj (t:=@tag n) (v:=v) (S:=S) hi hne
  refine Plan.tilted P tag S hi hne (fun _ _ _ => rfl) (K:=6001) (by omega) hr hcap ?_ ?_ ?_
  · intro z a ha b hb ne
    have empty (x : Option (Site n × Bool)) : (Plan.withRoot v tag x).omitSet = ∅ := by
      cases x <;> rfl
    simp only [empty]
    exact cap z _ (root_site ha) _ (root_site hb) (fun e => ne (hinj ha hb e))
  · intro a z
    unfold mixed
    split
    · exact (scan_trials c.scan).x0 _ _
    · exact (scan_trials c.scan).y0 _ _
  · intro a z
    simp only [Book.view,tag,seen z,and_true,mixed]
    split
    · exact le_rfl
    · exact (z.property.1.bounds _ (seen z _)).2.2

lemma board_crude (P : Average c.scan.Reach c.scan.m zeroBook E)
    (s : Finset (Site n × Bool)) (hi : Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s)
    (hne : ∀ j ∈ s, j.1 ≠ v) (hc : s.card ≤ 3000 * 2) :
    E (fun z => c.scan.Z v z * ∏ j ∈ s, mixed wins pays j z) ≤
      c.scan.m ^ s.card * crudeFactor :=
  rooted P hi hne hc (by norm_num : (0:ℝ) ≤ 5) le_rfl
    (fun z _ _ _ _ ne => Board.joint_coarse z ne _ _)

lemma board_sharp (P : Average c.scan.Reach c.scan.m zeroBook E)
    (s : Finset (Site n × Bool)) (hi : Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s)
    (hne : ∀ j ∈ s, j.1 ≠ v) (hc : s.card ≤ 3000 * 2)
    (h : separated (close c.H) v (s.image Prod.fst)) :
    E (fun z => c.scan.Z v z * ∏ j ∈ s, mixed wins pays j z) ≤ c.scan.m ^ s.card * 2 :=
  rooted P hi hne hc (by rw [c.tiny]; norm_num : (0:ℝ) ≤ 4*c.δ) (exp_ok c)
    (fun z _ a _ b ne => Board.joint_fine z ne (root_height h a b ne) _ _)

end
end Heil.Rate
