import ArcPairs

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open scoped Classical
noncomputable section
variable {n : ℕ}

def point (v : Site n) : ℝ := ((v.1.val:ℝ)+1/2)/n
def mass (v : Site n) : ℝ := hand (point v) / n
def layerMass (v : Site n) (a : ℕ) : ℝ := hand (point v - (a:ℝ)/n) / n
def risk (v : Site n) :=
  ∑ p ∈ past v, mass p.1 * mass p.2
def lineTerm (v : Site n) (a b : ℕ) : ℝ :=
  (layer v a b).card * (layerMass v a * layerMass v b)

lemma point_range (v : Site n) : (v.1.val:ℝ)/n ≤ point v ∧ point v ≤ 1 := by
  have np : 0 < n := Nat.zero_lt_of_lt v.1.isLt
  have vx : (v.1.val:ℝ)+1 ≤ n := by exact_mod_cast v.1.isLt
  unfold point
  constructor
  · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [div_le_iff₀ (by positivity)]
    linarith

lemma layer_mass {v i : Site n} (a : ℕ) (hi : i.1.val ≤ v.1.val) (h : distX v i = a) :
    mass i = layerMass v a := by
  unfold mass layerMass point
  rw [←h,distX,Nat.cast_sub hi]
  congr 2
  ring

lemma mass_range (v : Site n) : 0 < mass v ∧ mass v ≤ 199/(100*n) := by
  have np : 0 < n := Nat.zero_lt_of_lt v.1.isLt
  have u : 0 ≤ point v := by unfold point; positivity
  obtain ⟨a,b⟩ := hand_range u (point_range v).2
  unfold mass
  refine ⟨by positivity,?_⟩
  rw [show 199/(100*(n:ℝ)) = (199/100)/n by ring]
  exact div_le_div_of_nonneg_right b (by positivity)

lemma layer_total (v : Site n) (a b : ℕ) :
    (∑ p ∈ layer v a b, mass p.1 * mass p.2) = lineTerm v a b := by
  unfold lineTerm
  rw [←nsmul_eq_mul,←sum_const]
  apply sum_congr rfl
  rintro ⟨i,j⟩ hp
  obtain ⟨⟨u,w⟩,z⟩ := layer_iff.mp hp
  have h := past_shape u
  have x : i.1.val ≤ v.1.val := by omega
  have y : j.1.val ≤ v.1.val := by omega
  exact congrArg₂ (· * ·) (layer_mass a x w) (layer_mass b y z)

theorem risk_layers (v : Site n) :
    risk v = lineTerm v 0 0 + triSum v.1.val (lineTerm v) := by
  let h := fun p : Site n × Site n => distX v p.1
  let g := fun p : Site n × Site n => distX v p.2
  let w := fun p : Site n × Site n => mass p.1 * mass p.2
  have ha : ∀ p ∈ past v, h p ∈ insert 0 (Icc 1 v.1.val) := by
    rintro ⟨i,j⟩ hp
    exact mem_insert.mpr ((past_gaps hp).imp And.left And.left)
  rw [show risk v = ∑ p ∈ past v, w p from rfl,←sum_fiberwise_of_maps_to ha]
  rw [sum_insert (by simp)]
  unfold triSum
  congr 1
  · have hz : (past v).filter (fun p => h p = 0) = layer v 0 0 := by
      apply Finset.ext
      rintro ⟨i,j⟩
      rw [layer_iff,mem_filter]
      change ((i,j) ∈ past v ∧ distX v i = 0) ↔ _
      exact ⟨fun ⟨p,z⟩ => ⟨⟨p,z⟩,by
        have w' := past_gaps p
        simp only [mem_Icc,mem_Ico] at w'
        omega⟩,And.left⟩
    rw [hz]
    exact layer_total v 0 0
  · apply sum_congr rfl
    intro a ha'
    have hb : ∀ p ∈ (past v).filter (fun p => h p = a), g p ∈ Ico 1 a := by
      rintro ⟨i,j⟩ hp
      obtain ⟨u,z⟩ := mem_filter.mp hp
      change distX v i = a at z
      have hh := (mem_Icc.mp ha').1
      rcases past_gaps u with q|q
      · omega
      · rw [←z]; exact q.2
    rw [←sum_fiberwise_of_maps_to hb]
    exact sum_congr rfl fun b _ => layer_total v a b

end
end ArcColour
