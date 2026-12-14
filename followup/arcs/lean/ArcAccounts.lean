import ArcGroups

open Finset
noncomputable section
namespace ArcLift

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
  {S : Finset K} {y : K → K} {z z' : K}

lemma tangent_count (sim : Simple y S) (inj : Set.InjOn y S) (hn : z ≠ 0) :
    ((singles y S z).card:ℝ) ≤ 2*((Fintype.card K:ℝ)-S.card) := by
  have h : S.card ≤ Fintype.card K := card_le_univ _
  rw [← Nat.cast_sub h]
  exact_mod_cast tangent_bound sim inj hn

/-- Abstract two-direction moment lemma. L counts the selected lifts.
W and V are the two contributions to the diagonal second moment. -/
theorem bound_of_moments (sim : Simple y S) (inj : Set.InjOn y S)
    (hz : z ≠ 0) (hz' : z' ≠ 0)
    (L W V : K → ℝ) {q r : ℝ} (hq : 6 ≤ q) (hr : 0 ≤ r) (hu : r ≤ 1)
    (nonneg : ∀ i ∈ S, 0 ≤ L i) (cap : ∀ i ∈ S, L i ≤ 2*q+2)
    (rare : ((S.filter fun i => 2*q < L i).card:ℝ) ≤ Fintype.card K*r)
    (pointW : ∀ i ∈ S, (L i)^3 ≤ W i) (pointV : ∀ i ∈ S, (L i)^3 ≤ V i)
    (iso : ∀ i ∈ S, 4*(L i)^3-8*L i ≤ W i+V i)
    (projW : Projected S y z L W) (projV : Projected S y z' L V)
    (upper : (∑ i ∈ S, W i)+(∑ i ∈ S, V i) ≤ 32*Fintype.card K*(q+r)^3-
       32*((Fintype.card K:ℝ)-S.card)*(q^3-q)+8*∑ i ∈ S, L i) :
    (∑ i ∈ S, L i) < 8/5*(q+r)*Fintype.card K := by
  let T := singles y S z
  let U := singles y S z'
  let E := excess T U L q
  have ts : T ⊆ S := filter_subset _ _
  have us : U ⊆ S := filter_subset _ _
  have et : (∑ i ∈ S, E i) ≤ (T.card:ℝ)+U.card := by
    rw [← flag_sum ts,← flag_sum us,← sum_add_distrib]
    refine sum_le_sum ?_
    intro i _
    by_cases h : i ∈ T <;> by_cases h' : i ∈ U <;>
      by_cases l : 2*q < L i <;> norm_num [E,excess,flag,h,h',l]
  have ne : 0 ≤ ∑ i ∈ S, E i := by
    apply sum_nonneg
    intro i _
    unfold E excess
    split <;> norm_num
  have bound : (∑ i ∈ S, E i) ≤ Fintype.card K*r := by
    apply le_trans _ rare
    let R := S.filter fun i => 2*q < L i
    have sub : R ⊆ S := filter_subset _ _
    rw [← flag_sum sub]
    refine sum_le_sum ?_
    intro i hi
    by_cases h : i ∈ T <;> by_cases h' : i ∈ U <;>
      by_cases l : 2*q < L i <;> norm_num [E,R,excess,flag,h,h',l,hi]
  have p : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have total : (T.card:ℝ)+U.card ≤ 4*((Fintype.card K:ℝ)-S.card) := by
    unfold T U
    linarith only [tangent_count sim inj hz,tangent_count sim inj hz']
  apply long_finish p hq hr hu et ne total bound upper
  let a := scale (q+r)
  have ha : 0 ≤ a := by unfold a scale; linarith
  have pw := pair_account ha nonneg projW
  have pv := pair_account ha nonneg projV
  have localineq := sum_le_sum (s:=S) (fun i hi =>
    local_account T U L W V i hq hr hu (nonneg i hi) (cap i hi)
      (pointW i hi) (pointV i hi) (iso i hi))
  simp only [sum_add_distrib,← mul_sum,flag_sum ts,flag_sum us,cost,sum_sub_distrib,
    sum_const,nsmul_eq_mul] at localineq
  dsimp only
  dsimp only [T,U] at localineq ⊢
  unfold E T U
  unfold a at pw pv
  linarith only [localineq,pw,pv]

end ArcLift
