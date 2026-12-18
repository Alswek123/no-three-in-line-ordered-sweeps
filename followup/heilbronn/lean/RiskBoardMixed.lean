import MomProcess
import RiskLoss
import Sweep

namespace Heil.Risk
open Finset Mom
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {n : ℕ} {c : Board n} {E : (c.Final → ℝ) → ℝ}
variable {v i j : Site n} {S : Finset (Site n × Bool)}

def tag (p : Site n × Bool) : Tag (Site n) := ⟨p.1,∅,p.2⟩

lemma root_site {p : Option (Site n × Bool)} (h : p ∈ Plan.extra S) :
    (Plan.withRoot v tag p).site ∈ insert v (S.image Prod.fst) := by
  cases p with
  | none => exact mem_insert_self _ _
  | some p => exact mem_insert_of_mem (mem_image_of_mem Prod.fst (Plan.extra_mem.mp h))

lemma root_height {H : ℕ} (h : separated (close H) v (S.image Prod.fst))
    (hi : i ∈ insert v (S.image Prod.fst)) (hj : j ∈ insert v (S.image Prod.fst))
    (hne : i ≠ j) : H < height i j := by
  rcases mem_insert.mp hi with rfl|u <;> rcases mem_insert.mp hj with e|w
  · exact False.elim (hne e.symm)
  · rw [geo_height_comm]
    exact lt_of_not_ge (h.1 _ w)
  · rw [e]; exact lt_of_not_ge (h.1 _ u)
  · exact lt_of_not_ge (h.2 _ u _ w hne)

def crudeFactor := Real.exp ((401:ℝ)^2 * 5)

lemma crudeFactor_nonneg : 0 ≤ crudeFactor := (Real.exp_pos _).le

lemma exp_ok (c : Board n) : Real.exp ((401:ℝ)^2 * (4*c.δ)) ≤ 2 := by
  have a := Real.add_one_le_exp (-((401:ℝ)^2 * (4*c.δ)))
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _)] at a
  have e := c.tiny
  rw [e] at a ⊢
  linarith only [a]

theorem rooted (P : Average c.scan.Reach c.scan.m zeroBook E) {r C : ℝ}
    (hi : Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑S)
    (hne : ∀ j ∈ S, j.1 ≠ v)
    (hc : S.card ≤ 200 * 2)
    (hr : 0 ≤ r) (hC : Real.exp ((401:ℝ)^2 * r) ≤ C)
    (cap : ∀ z : c.Final, ∀ i ∈ insert v (S.image Prod.fst),
      ∀ j ∈ insert v (S.image Prod.fst), i ≠ j → z.val.joint i j ∅ ∅ ≤ r) :
    E (fun z => c.scan.Z v z * ∏ j ∈ S, mixed wins pays j z) ≤ c.scan.m ^ S.card * C := by
  have hcap : Real.exp (((401:ℕ):ℝ)^2 * r) ≤ C := by simpa only [Nat.cast_ofNat] using hC
  have hinj := Plan.extra_inj (t:=@tag n) (v:=v) (S:=S) hi hne
  refine Plan.tilted P tag S hi hne (fun _ _ _ => rfl) (K:=401) (by omega) hr hcap ?_ ?_ ?_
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

end
end Heil.Risk

