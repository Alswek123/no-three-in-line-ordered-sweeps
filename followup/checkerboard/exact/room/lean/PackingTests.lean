import PackingCone

open MeasureTheory Set
namespace CompactPacking
noncomputable section

theorem int_test {p : ℝ → ℝ} (hp : Continuous p) (b : ∀ t, p t ∈ Icc 0 1)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable p μ := by
  apply (integrable_const (μ := μ) (1:ℝ)).mono' hp.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x =>
    by rw [Real.norm_eq_abs,abs_of_nonneg (b x).1]; exact (b x).2

/-- Continuous functions with values between zero and one test domination. -/
theorem domination {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (test : ∀ p : ℝ → ℝ, Continuous p → (∀ t, p t ∈ Icc 0 1) →
      (∫ t, p t ∂μ) ≤ ∫ t, p t ∂ν) : μ ≤ ν := by
  rw [Measure.le_iff]
  intro B hB
  by_contra! bad
  obtain ⟨K,k,hK,small⟩ := hB.exists_lt_isCompact_of_ne_top (measure_ne_top μ B) bad
  obtain ⟨U,e,hU,large⟩ := hK.exists_isOpen_lt_of_lt _ (lt_of_le_of_lt (measure_mono k) small)
  have dis : Disjoint Uᶜ K := Set.disjoint_left.mpr fun x hx hk => hx (e hk)
  obtain ⟨p,a,b,c⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK.isClosed dis
  have left : K.indicator (1 : ℝ → ℝ) ≤ p := by
    intro t
    by_cases tK : t ∈ K
    · rw [indicator_of_mem tK,b tK]
    rw [indicator_of_not_mem tK]
    exact (c t).1
  have right : ⇑p ≤ U.indicator (1 : ℝ → ℝ) := by
    intro t
    by_cases tU : t ∈ U
    · rw [indicator_of_mem tU]
      exact (c t).2
    rw [indicator_of_not_mem tU,a (show t ∈ Uᶜ from tU)]
    exact le_rfl
  have cost : μ.real K ≤ ν.real U := by
    rw [← integral_indicator_one hK.measurableSet,← integral_indicator_one hU.measurableSet]
    apply le_trans _ ((test p p.continuous c).trans _)
    · exact integral_mono ((integrable_const _).indicator hK.measurableSet)
        (int_test p.continuous c μ) left
    exact integral_mono (int_test p.continuous c ν)
      ((integrable_const _).indicator hU.measurableSet) right
  exact not_lt_of_ge cost ((ENNReal.toReal_lt_toReal (measure_ne_top ν U) (measure_ne_top μ K)).mpr large)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]

theorem represent (L : C(K,ℝ) →ₗ[ℝ] ℝ) (pos : ∀ f, (∀ x, 0 ≤ f x) → 0 ≤ L f) :
    ∃ μ : Measure K, IsFiniteMeasure μ ∧ ∀ f : C(K,ℝ), (∫ x, f x ∂μ) = L f := by
  let R : CompactlySupportedContinuousMap K ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap
      map_add' := fun a b => L.map_add a.toContinuousMap b.toContinuousMap
      map_smul' := fun t a => L.map_smul t a.toContinuousMap }
  have h : ∀ f, 0 ≤ f → 0 ≤ R f := fun f hf => pos _ (fun x => hf x)
  let μ := RealRMK.rieszMeasure h
  let g : CompactlySupportedContinuousMap K ℝ :=
    ⟨1,HasCompactSupport.of_compactSpace (1:C(K,ℝ))⟩
  have up := RealRMK.rieszMeasure_le_of_eq_one h (f := g)
    (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)
  have fin : IsFiniteMeasure μ := ⟨up.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨μ,fin,fun f => ?_⟩
  exact RealRMK.integral_rieszMeasure h ⟨f,HasCompactSupport.of_compactSpace f⟩

end
end CompactPacking
