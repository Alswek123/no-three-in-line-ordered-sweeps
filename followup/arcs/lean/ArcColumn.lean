import ArcAffine

open Finset
noncomputable section
namespace ArcLift

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
  {D : Finset K} {y : K → K}

lemma image_bound (sim : Simple y D) (inj : Set.InjOn y D) :
    3*(D.image (diagonal y 1)).card ≤ 2*Fintype.card K := by
  let f := diagonal y 1
  let T := singles y D 1
  let B := D.image f
  let w : K → ℕ := fun i => 1+(if i ∈ T then 1 else 0)
  have maps : ∀ i ∈ D, f i ∈ B := fun i hi => mem_image_of_mem f hi
  have each (t) (ht : t ∈ B) : 2 ≤ ∑ i ∈ D.filter (fun i => f i = t), w i := by
    let U := fiber D f t
    obtain ⟨i,hi,e⟩ := mem_image.mp ht
    have h : i ∈ U := mem_filter.mpr ⟨hi,e⟩
    change 2 ≤ ∑ i ∈ U, w i
    by_cases h1 : U.card = 1
    · have yes : i ∈ T := (is_alone h).mpr h1
      apply le_trans _ (single_le_sum (f:=w) (fun _ _ => Nat.zero_le _) h)
      simp [w,yes]
    · have npos := card_pos.mpr (show U.Nonempty from ⟨i,h⟩)
      have bound : 2 ≤ U.card := by omega
      unfold w
      rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one]
      omega
  have s := sum_le_sum each
  have cut : D.filter (fun i => i ∈ T) = T := by
    have ss : T ⊆ D := filter_subset _ _
    ext i
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨ss h,h⟩⟩
  rw [sum_fiberwise_of_maps_to maps w,sum_const,smul_eq_mul] at s
  unfold w at s
  rw [sum_add_distrib,← sum_filter,cut,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,mul_one,mul_one] at s
  have t : T.card ≤ 2*(Fintype.card K-D.card) := tangent_bound sim inj one_ne_zero
  have e := card_image_le (s:=D) (f:=f)
  have hh := card_le_univ D
  change 3*B.card ≤ 2*Fintype.card K
  change B.card ≤ D.card at e
  omega

variable {S : Finset (K × K)}

lemma column_bound (arc : Arc S) (bad : ¬ Set.InjOn (Prod.fst : K × K → K) S) :
    3*(S.image Prod.fst).card ≤ 2*Fintype.card K+3 := by
  unfold Set.InjOn at bad
  push_neg at bad
  obtain ⟨a,ha,b,hb,e,ne⟩ := bad
  let T := (offLine S a).image (chart a b)
  have hb' : a.2 ≠ b.2 := fun h => ne (Prod.ext e h)
  obtain ⟨asc,hor,ver⟩ := chart_conditions arc ha hb e ne
  obtain ⟨y,data,inj,sim⟩ := graph_exists asc hor ver
  let I := (T.image Prod.fst).image (diagonal y 1)
  let read := fun t : K => a.1+(a.2-b.2)/t
  have subset : S.image Prod.fst ⊆ insert a.1 (I.image read) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    by_cases h : v.1 = a.1
    · exact mem_insert.mpr (Or.inl h)
    have ht : chart a b v ∈ T := mem_image_of_mem _ (mem_filter.mpr ⟨hv,h⟩)
    apply mem_insert.mpr
    right
    refine mem_image.mpr ⟨_,mem_image_of_mem _ (mem_image_of_mem Prod.fst ht),?_⟩
    unfold read diagonal
    rw [← data _ ht,one_mul]
    have val : (chart a b v).2-(chart a b v).1 = (a.2-b.2)/(v.1-a.1) := by
      simp only [chart,bearing,← e]
      rw [← sub_div]
      ring
    rw [val]
    have d := sub_ne_zero.mpr hb'
    have d' := sub_ne_zero.mpr h
    field_simp
  have count := (card_le_card subset).trans (card_insert_le _ _)
  have e1 : (I.image read).card ≤ I.card := card_image_le
  have e2 : 3*I.card ≤ 2*Fintype.card K := image_bound sim inj
  omega

end ArcLift
