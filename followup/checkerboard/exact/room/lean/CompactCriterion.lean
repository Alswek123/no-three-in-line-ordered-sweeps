import PackingTests

open MeasureTheory Set
namespace CompactPacking
noncomputable section

variable {I K : Type*} [Fintype I] [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]

/-- If all continuous nonnegative covers cost at least M, there exists
a measure of mass M dominated in every projection by its budget.
The family of continuous projections is finite. -/
theorem pack {F : I → K → ℝ} (c : ∀ i, Continuous (F i)) {ν : I → Measure ℝ}
    [∀ i, IsFiniteMeasure (ν i)] {M : ℝ} (hm : 0 ≤ M) (h : Fair F ν M) :
    ∃ μ : Measure K, IsFiniteMeasure μ ∧ μ.real univ = M ∧ ∀ i, μ.map (F i) ≤ ν i := by
  classical
  obtain ⟨L,D⟩ := functional hm h
  have trivial_case (f : C(K,ℝ)) (k : ℝ) (low : ∀ x, k ≤ f x) : k*M ≤ L f := by
    have a := D f 0 (zero_valid ν) k (by
      intro x
      simpa [load] using low x)
    simpa [cost] using a
  have pos (f : C(K,ℝ)) (low : ∀ x, 0 ≤ f x) : 0 ≤ L f := by
    simpa using trivial_case f 0 low
  obtain ⟨μ,fin,rep⟩ := represent L pos
  refine ⟨μ,fin,?_,?_⟩
  · have a := trivial_case 1 1 (fun _ => le_rfl)
    have b := trivial_case (-1) (-1) (fun _ => le_rfl)
    rw [map_neg] at b
    have total := rep 1
    change (∫ _ : K, (1 : ℝ) ∂μ) = L 1 at total
    rw [integral_const,smul_eq_mul,mul_one] at total
    linarith only [a,b,total]
  intro i
  apply domination
  intro p hp pb
  let P : I → ℝ → ℝ := fun j => if j = i then p else 0
  have v : Valid ν P := by
    refine ⟨?_,?_,?_⟩
    · intro j
      unfold P
      split
      · exact hp
      exact continuous_const
    · intro j t
      unfold P
      split
      · exact (pb t).1
      exact le_rfl
    intro j
    unfold P
    split
    · exact int_test hp pb _
    exact integrable_zero _ _ _
  have val (x : K) : load F P x = p (F i x) := by
    unfold load
    rw [Finset.sum_eq_single i]
    · simp [P]
    · intro j _ k
      simp [P,k]
    simp
  have cost' : cost ν P = ∫ t, p t ∂(ν i) := by
    unfold cost
    rw [Finset.sum_eq_single i]
    · simp [P]
    · intro j _ k
      simp [P,k]
    simp
  let f : C(K,ℝ) := ⟨fun x => p (F i x),hp.comp (c i)⟩
  have bound := D (-f) P v 0 (by
    intro x
    rw [val,ContinuousMap.neg_apply]
    change 0 ≤ -p (F i x)+p (F i x)
    exact (neg_add_cancel _).ge)
  rw [map_neg,cost',← rep f] at bound
  rw [integral_map (c i).measurable.aemeasurable hp.aestronglyMeasurable]
  change (∫ x, f x ∂μ) ≤ _
  linarith only [bound]

omit [CompactSpace K] [T2Space K] in
/-- The reverse direction uses just the pointwise cover and integration. -/
theorem fair_of_measure {F : I → K → ℝ} (c : ∀ i, Continuous (F i)) {ν : I → Measure ℝ}
    (μ : Measure K) [IsFiniteMeasure μ] (h : ∀ i, μ.map (F i) ≤ ν i) :
    Fair F ν (μ.real univ) := by
  intro P v cover
  have integrable (i : I) : Integrable (fun x => P i (F i x)) μ :=
    (integrable_map_measure (v.cont i).aestronglyMeasurable (c i).measurable.aemeasurable).mp
      ((v.int i).mono_measure (h i))
  have bound : (∫ _ : K, (1:ℝ) ∂μ) ≤ ∫ x, ∑ i, P i (F i x) ∂μ :=
    integral_mono (integrable_const _) (integrable_finset_sum _ (fun i _ => integrable i)) cover
  rw [integral_const,smul_eq_mul,mul_one,integral_finset_sum _ (fun i _ => integrable i)] at bound
  apply bound.trans
  apply Finset.sum_le_sum
  intro i _
  rw [← integral_map (c i).measurable.aemeasurable (v.cont i).aestronglyMeasurable]
  exact integral_mono_measure (h i) (Filter.Eventually.of_forall (v.pos i)) (v.int i)

theorem criterion {F : I → K → ℝ} (c : ∀ i, Continuous (F i)) {ν : I → Measure ℝ}
    [∀ i, IsFiniteMeasure (ν i)] {M : ℝ} (hm : 0 ≤ M) :
    Fair F ν M ↔ ∃ μ : Measure K, IsFiniteMeasure μ ∧ μ.real univ = M ∧
       ∀ i, μ.map (F i) ≤ ν i := by
  refine ⟨pack c hm,?_⟩
  rintro ⟨μ,fin,rfl,h⟩
  exact fair_of_measure c μ h

#print axioms CompactPacking.criterion

end
end CompactPacking
