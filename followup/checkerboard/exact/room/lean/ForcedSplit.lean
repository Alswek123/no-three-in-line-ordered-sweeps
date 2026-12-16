import CompactCriterion
import Split

namespace Board
noncomputable section
open MeasureTheory Set CompactPacking

namespace Realization
abbrev Box := (Icc (-1:ℝ) 1) × (Icc (-1:ℝ) 1)
def unfoldPoint (q : Box) : Planar := ((q.1.val+q.2.val)/2,(q.1.val-q.2.val)/2)
def views : Fin 4 → Planar → ℝ := ![addLine,subLine,Prod.fst,Prod.snd]
def proj (i : Fin 4) := views i ∘ unfoldPoint

theorem unfold_cont : Continuous unfoldPoint := by unfold unfoldPoint; fun_prop

theorem views_cont (i : Fin 4) : Continuous (views i) := by
  fin_cases i
  · exact (show Continuous addLine by unfold addLine; fun_prop)
  · exact (show Continuous subLine by unfold subLine; fun_prop)
  · exact continuous_fst
  exact continuous_snd

theorem proj_cont (i : Fin 4) : Continuous (proj i) := (views_cont i).comp unfold_cont

theorem unfolds (q : Box) :
    |(unfoldPoint q).1| + |(unfoldPoint q).2| ≤ 1 := by
  obtain ⟨a,b⟩ := q.1.property
  obtain ⟨c,d⟩ := q.2.property
  change |(q.1.val+q.2.val)/2|+|(q.1.val-q.2.val)/2| ≤ 1
  rcases le_total 0 ((q.1.val+q.2.val)/2) with x|x <;>
    rcases le_total 0 ((q.1.val-q.2.val)/2) with y|y
  · rw [abs_of_nonneg x,abs_of_nonneg y]
    linarith
  · rw [abs_of_nonneg x,abs_of_nonpos y]
    linarith
  · rw [abs_of_nonpos x,abs_of_nonneg y]
    linarith
  rw [abs_of_nonpos x,abs_of_nonpos y]
  linarith

theorem price_lower (r : Root) : Fair proj (fun _ => capacity) (alpha r) := by
  intro P valid h
  have good (i : Fin 4) : ValidPrice (P i) := ⟨valid.cont i,fun t _ => valid.pos i t⟩
  have cover : SquareCover (P 0) (P 1) (P 2) (P 3) := by
    intro a b ha hb
    have w := h (⟨a,abs_le.mp ha⟩,⟨b,abs_le.mp hb⟩)
    rw [load,Fin.sum_univ_four] at w
    change 1 ≤ P 0 ((a+b)/2+(a-b)/2) + P 1 ((a+b)/2-(a-b)/2) +
      P 2 ((a+b)/2) + P 3 ((a-b)/2) at w
    rwa [show (a+b)/2+(a-b)/2 = a by ring,show (a+b)/2-(a-b)/2 = b by ring] at w
  rw [cost,Fin.sum_univ_four]
  rw [(capacity_integral (valid.cont 0)).2,(capacity_integral (valid.cont 1)).2,
    (capacity_integral (valid.cont 2)).2,(capacity_integral (valid.cont 3)).2]
  exact square_lower r (good 0) (good 1) (good 2) (good 3) cover

set_option maxHeartbeats 900000 in
theorem packing_exists (r : Root) :
    ∃ μ : Measure Planar, IsFiniteMeasure μ ∧ DiamondPacking μ ∧ μ.real univ = alpha r := by
  haveI : IsFiniteMeasure capacity := by unfold capacity; infer_instance
  have hm : 0 ≤ alpha r := by linarith only [(alpha_range r).1]
  obtain ⟨m,fin,mass,cap⟩ :=
    pack proj_cont (ν := fun _ => capacity) hm (price_lower r)
  have v (i : Fin 4) : (m.map unfoldPoint).map (views i) ≤ capacity := by
    rw [Measure.map_map (views_cont i).measurable unfold_cont.measurable]
    exact cap i
  have support : ∀ᵐ p ∂m.map unfoldPoint, |p.1|+|p.2| ≤ 1 := by
    have a : MeasurableSet {p : Planar | |p.1|+|p.2| ≤ 1} :=
      (isClosed_le (continuous_fst.abs.add continuous_snd.abs) continuous_const).measurableSet
    rw [ae_map_iff unfold_cont.measurable.aemeasurable a]
    exact Filter.Eventually.of_forall unfolds
  refine ⟨m.map unfoldPoint,inferInstance,⟨support,v 2,v 3,v 0,v 1⟩,?_⟩
  rw [measureReal_def,Measure.map_apply unfold_cont.measurable MeasurableSet.univ,preimage_univ]
  exact mass

end Realization

/-- Every finite packing of maximum mass has the same split marginals.
There exists such a packing. No assumption of symmetry or a density. -/
theorem full_contacts :
    ∃ (r : Root) (v : Profile), v.Exact r ∧
    401*(alpha r)^3-1744*(alpha r)^2+2240*(alpha r)-768 = 0 ∧
    1.5768233968738 < alpha r ∧ alpha r < 1.5768233968739 ∧
    ValidPrice v.A ∧ ValidPrice v.D ∧ SquareCover v.A v.A v.D v.D ∧
    toll v.A + toll v.A + toll v.D + toll v.D = alpha r ∧
    (∀ R S, |R|+|S| ≤ 1 → (v.bill R S = 1 ↔ v.contacts R S)) ∧
    (∃ μ : Measure Planar, IsFiniteMeasure μ ∧ DiamondPacking μ ∧ μ.real univ = alpha r) ∧
    ∀ μ : Measure Planar, IsFiniteMeasure μ → DiamondPacking μ →
    μ.real univ ≤ alpha r ∧ Integrable v.errorDist μ ∧
    (∫ p, v.errorDist p ∂μ) ≤ 1000*(alpha r - μ.real univ) ∧
    (μ.real univ = alpha r → v.Saturated μ ∧ v.SplitMarginals μ ∧
      μ.real v.heart = 4*v.h ∧ μ.real v.heartᶜ = 4*(1-v.d)) := by
  obtain ⟨r⟩ := rootExists
  obtain ⟨v,ex,a,_⟩ := profile_attain r
  refine ⟨r,v,ex,alpha_cubic r,(alpha_range r).1,(alpha_range r).2,
    ⟨v.a_cont,fun x _ => v.a_pos x⟩,⟨v.d_cont,fun x _ => v.d_pos x⟩,
    expand_cover a.2.2.2.2,Profile.price_sum ex,fun _ _ h => v.contact_iff ex.bal ex.tight h,
    Realization.packing_exists r,?_⟩
  intro μ fin h
  obtain ⟨b,i,d,s⟩ := Profile.mass_bound ex h
  refine ⟨b,i,d,fun k => ?_⟩
  have p := v.projection_split h (s k)
  exact ⟨s k,p,v.split_mass p⟩

#print axioms Board.full_contacts

end
end Board
