import Saturation

/-!
Two rules. Sorting an unordered pair does not change its pooled law.
A full signed projection gives twice length on every positive subband.
-/
namespace Board
noncomputable section
open MeasureTheory Set Filter

abbrev Planar := ℝ × ℝ
def pool (μ : Measure Planar) (X Y : Planar → ℝ) := μ.map X + μ.map Y
def fourLengths (T : Set ℝ) : Measure ℝ := (volume.restrict T + volume.restrict T) +
    (volume.restrict T + volume.restrict T)

theorem pooled_pair (μ : Measure Planar) {X Y F G : Planar → ℝ}
    (hx : Continuous X) (hy : Continuous Y) (hf : Continuous F) (hg : Continuous G)
    (pair : ∀ p, (X p = |F p| ∧ Y p = |G p|) ∨ (X p = |G p| ∧ Y p = |F p|)) :
    pool μ X Y = pool μ (fun p => |F p|) (fun p => |G p|) := by
  have f := hf.abs.measurable
  have g := hg.abs.measurable
  ext T ht
  unfold pool
  rw [Measure.add_apply,Measure.add_apply,Measure.map_apply hx.measurable ht,
    Measure.map_apply hy.measurable ht,Measure.map_apply f ht,Measure.map_apply g ht,
    ← measure_union_add_inter _ (hy.measurable ht),← measure_union_add_inter _ (g ht)]
  congr 1
  all_goals apply congrArg (fun Z : Set Planar => μ Z)
  · ext p
    simp only [mem_union,mem_preimage,Function.comp_apply]
    rcases pair p with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    exact or_comm
  ext p
  simp only [mem_inter_iff,mem_preimage,Function.comp_apply]
  rcases pair p with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
  exact and_comm

theorem abs_volume {T : Set ℝ} (ht : MeasurableSet T) (h : ∀ t ∈ T, 0 < t) :
    volume ((fun t : ℝ => |t|) ⁻¹' T) = volume T + volume T := by
  have ident : (fun t : ℝ => |t|) ⁻¹' T = T ∪ (Neg.neg ⁻¹' T) := by
    ext t
    simp only [mem_preimage,mem_union]
    rcases le_total 0 t with k|k
    · rw [abs_of_nonneg k]
      exact ⟨Or.inl,fun w => w.elim id fun q => False.elim (by have := h _ q; linarith)⟩
    rw [abs_of_nonpos k]
    exact ⟨Or.inr,fun w => w.elim (fun q => False.elim (by have := h _ q; linarith)) id⟩
  have dis : Disjoint T (Neg.neg ⁻¹' T) := by
    rw [Set.disjoint_left]
    intro t a b
    change -t ∈ T at b
    linarith only [h _ a,h _ b]
  have a : volume (Neg.neg ⁻¹' T) = volume T := by
    simpa using Real.volume_preimage_mul_left (show (-1:ℝ) ≠ 0 by norm_num) T
  rw [ident,measure_union dis (measurable_neg ht),a]

theorem absolute_full {μ : Measure Planar} {F : Planar → ℝ} {A T : Set ℝ}
    (hf : Continuous F) (full : fills μ F A) (ht : MeasurableSet T)
    (positive : ∀ t ∈ T, 0 < t)
    (inside : ∀ t : ℝ, |t| ∈ T → t ∈ A ∧ |t| ≤ 1) :
    (μ.map (fun p => |F p|)).restrict T = volume.restrict T + volume.restrict T := by
  ext B hb
  have g : Measurable (fun t : ℝ => |t|) := continuous_id.abs.measurable
  let Z := (fun t : ℝ => |t|) ⁻¹' (B ∩ T)
  have hz : MeasurableSet Z := g (hb.inter ht)
  have za : Z ⊆ A := fun t k => (inside t k.2).1
  have zc : Z ⊆ Icc (-1:ℝ) 1 := fun t k => abs_le.mp (inside t k.2).2
  have q := congrArg (fun m : Measure ℝ => m Z) full
  change (μ.map F).restrict A Z = capacity.restrict A Z at q
  unfold capacity at q
  rw [Measure.restrict_apply hz,Measure.restrict_apply hz,inter_eq_self_of_subset_left za,
    Measure.restrict_apply hz,inter_eq_self_of_subset_left zc] at q
  rw [Measure.map_apply hf.measurable hz] at q
  rw [Measure.restrict_apply hb,Measure.map_apply hf.abs.measurable (hb.inter ht),
    Measure.add_apply,Measure.restrict_apply hb]
  exact q.trans (abs_volume (hb.inter ht) (fun t k => positive t k.2))

theorem pooled_band {μ : Measure Planar} {X Y F G : Planar → ℝ} {A T : Set ℝ}
    (hx : Continuous X) (hy : Continuous Y) (hf : Continuous F) (hg : Continuous G)
    (pair : ∀ p, (X p = |F p| ∧ Y p = |G p|) ∨ (X p = |G p| ∧ Y p = |F p|))
    (fullF : fills μ F A) (fullG : fills μ G A) (ht : MeasurableSet T)
    (positive : ∀ t ∈ T, 0 < t)
    (inside : ∀ t : ℝ, |t| ∈ T → t ∈ A ∧ |t| ≤ 1) :
    (pool μ X Y).restrict T = fourLengths T := by
  rw [pooled_pair μ hx hy hf hg pair]
  unfold pool fourLengths
  rw [Measure.restrict_add,absolute_full hf fullF ht positive inside,absolute_full hg fullG ht positive inside]

theorem select_pooled {μ : Measure Planar} {X Y : Planar → ℝ} {T : Set ℝ} {S : Set Planar}
    (hx : Continuous X) (hy : Continuous Y) (ht : MeasurableSet T)
    (law : (pool μ X Y).restrict T = fourLengths T)
    (a : ∀ᵐ p ∂μ, X p ∈ T ↔ p ∈ S) (b : ∀ᵐ p ∂μ, Y p ∈ T ↔ p ∈ S) :
    pool (μ.restrict S) X Y = fourLengths T := by
  have h₁ : X ⁻¹' T =ᵐ[μ] S := a.mono fun _ hp => propext hp
  have h₂ : Y ⁻¹' T =ᵐ[μ] S := b.mono fun _ hp => propext hp
  unfold pool at *
  rw [Measure.restrict_add,Measure.restrict_map hx.measurable ht,Measure.restrict_map hy.measurable ht,
    Measure.restrict_congr_set h₁,Measure.restrict_congr_set h₂] at law
  exact law

theorem select_one {μ : Measure Planar} {X Y : Planar → ℝ} {T : Set ℝ} {S : Set Planar}
    (hx : Continuous X) (hy : Continuous Y) (ht : MeasurableSet T)
    (law : (pool μ X Y).restrict T = fourLengths T)
    (a : ∀ᵐ p ∂μ, X p ∈ T ↔ p ∈ S) (b : ∀ᵐ p ∂μ, Y p ∉ T) :
    (μ.restrict S).map X = fourLengths T := by
  have h₁ : X ⁻¹' T =ᵐ[μ] S := a.mono fun _ hp => propext hp
  have h₂ : Y ⁻¹' T =ᵐ[μ] (∅ : Set Planar) := b.mono fun _ hp => propext (iff_false_intro hp)
  unfold pool at law
  rw [Measure.restrict_add,Measure.restrict_map hx.measurable ht,Measure.restrict_map hy.measurable ht,
    Measure.restrict_congr_set h₁,Measure.restrict_congr_set h₂,Measure.restrict_empty,Measure.map_zero,
    add_zero] at law
  exact law

theorem off_break {μ : Measure Planar} {F : Planar → ℝ} (hf : Continuous F)
    (h : μ.map F ≤ capacity) (a : ℝ) : ∀ᵐ p ∂μ, |F p| ≠ a := by
  have k : μ.map F ≤ volume := h.trans Measure.restrict_le_self
  have single (t : ℝ) : ∀ᵐ p ∂μ, F p ≠ t := by
    apply ae_of_ae_map hf.measurable.aemeasurable (p := fun r => r ≠ t)
    rw [ae_iff]
    simp only [ne_eq,not_not,Set.setOf_eq_eq_singleton]
    exact le_antisymm ((k _).trans (by simp)) bot_le
  filter_upwards [single a,single (-a)] with p hp hn
  rcases le_total 0 (F p) with l|l
  · rwa [abs_of_nonneg l]
  rw [abs_of_nonpos l]
  exact fun e => hn (by linarith only [e])

end
end Board
