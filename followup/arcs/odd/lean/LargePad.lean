import LargeCentered

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

theorem make_pad [Infinite K] (s : Shift F K) (v : ι → F × F) (hv : Function.Injective v)
    {a : ℕ} (ha : 1 ≤ a) (hm : Fintype.card ι = Fintype.card F+1+a) :
    ∃ (B : Finset K) (P : Pencil ι K), B.card+1 = a ∧ Free P B ∧
      (∀ i, P.L.line i = s.graph (v i)) ∧ P.A = univ.image s.alpha ∪ B := by
  let U := univ.image s.alpha
  obtain ⟨B,hb,hc⟩ := (finite_toSet U).infinite_compl.exists_subset_card_eq (a-1)
  have dis : Disjoint U B :=
    disjoint_left.mpr (fun _ hx hy => hb hy hx)
  have meet : ∀ i j, ∃ x ∈ U,(s.graph (v i)).eval x = (s.graph (v j)).eval x := by
    intro i j
    obtain ⟨t,ht⟩ := shared_direction (v i) (v j)
    refine ⟨s.alpha t,mem_image_of_mem _ (mem_univ t),?_⟩
    rw [s.on_graph,s.on_graph,ht]
  let P : Pencil ι K :=
    { L := s.graphs v hv
      A := U ∪ B
      count := by
        rw [card_union_of_disjoint dis]
        unfold U
        rw [card_image_of_injective _ s.alpha_inj,card_univ,Fintype.card_option];omega
      meet := by
        intro i j _
        obtain ⟨x,hx,e⟩ := meet i j
        exact ⟨x,mem_union_left _ hx,e⟩ }
  refine ⟨B,P,by omega,?_,fun _ => rfl,rfl⟩
  intro i x hx
  rw [P.single_iff (mem_union_right _ hx)]
  have h : P.linesAt x (P.val i x) = {i} := by
    ext j
    rw [mem_singleton,P.at_mem]
    constructor
    · intro e
      by_contra ne
      obtain ⟨y,hy,ey⟩ := meet j i
      exact hb hx ((P.L.root_unique ne e (b:=y) ey).symm ▸ hy : x ∈ U)
    rintro rfl; rfl
  rw [h,card_singleton]

omit [Fintype F] in
theorem match_code (s : Shift F K) (v : ι → F × F) {P : Pencil ι K}
    (lines : ∀ i, P.L.line i = s.graph (v i)) (l : AffLine F) :
    P.through (s.code l) = affThrough v l := by
  ext i
  rw [P.through_iff,affThrough,mem_filter,and_iff_right (mem_univ i)]
  unfold Pencil.val
  rw [lines,Shift.code,s.on_graph,(s.beta_inj _).eq_iff]

theorem lift_count (s : Shift F K) (v : ι → F × F) {P : Pencil ι K} {B : Finset K}
    (lines : ∀ i, P.L.line i = s.graph (v i)) (hA : P.A = univ.image s.alpha ∪ B) :
    P.odds.card ≤ (affOdd v).card + Fintype.card ι * B.card := by
  let E := (univ : Finset ι).biUnion (fun i => B.image (P.mark i))
  have he : E.card ≤ Fintype.card ι * B.card := by
    apply card_biUnion_le.trans
    apply le_trans (b:=∑ _ : ι,B.card)
    · exact sum_le_sum fun _ _ => card_image_le
    simp
  have sub : P.odds ⊆ (affOdd v).image s.code ∪ E := by
    intro z hz
    obtain ⟨ht,ho⟩ := mem_filter.mp hz
    obtain ⟨ha,i,hi⟩ := P.mem_sites.mp ht
    rw [hA,mem_union] at ha
    rcases ha with ha|ha
    · obtain ⟨t,_,h⟩ := mem_image.mp ha
      let l : AffLine F := (t,intercept t (v i))
      have eq : s.code l = z := by
        refine Prod.ext h ?_
        have e := P.through_iff.mp hi
        change s.beta t (intercept t (v i)) = z.2
        rw [← s.on_graph,h,← lines]
        exact e
      apply mem_union_left
      refine mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,?_⟩,eq⟩
      rw [← match_code s v lines,eq]
      exact ho
    apply mem_union_right
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨z.1,ha,Prod.ext rfl (P.through_iff.mp hi)⟩⟩
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le he))

end Larger

end OddSecants
