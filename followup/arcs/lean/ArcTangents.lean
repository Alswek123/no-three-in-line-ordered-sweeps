import ArcProducts

/-! The tangent estimate in a direction of nonzero finite slope.
Coordinates are the graph of an injection on a subset of a finite field. -/
open Polynomial Finset
noncomputable section
namespace ArcLift

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

def singles (y : K → K) (S : Finset K) (z : K) : Finset K :=
  S.filter fun i => z ∉ (S.erase i).image (slope y i)

/-- Segre's estimate in the case of two injective axes.
No envelope or finite-geometry theorem is assumed. -/
theorem tangent_bound {y : K → K} {S : Finset K}
    (sim : Simple y S) (inj : Set.InjOn y S) {z : K} (nz' : z ≠ 0) :
    (singles y S z).card ≤ 2 * (Fintype.card K - S.card) := by
  let k := Fintype.card K - S.card
  let G := rootsOf (univ \ S)
  have eq : (univ \ S).card = k := by rw [card_sdiff (subset_univ S),card_univ]
  have g : G.natDegree = k := (roots_deg _).trans eq
  have g' : G.coeff k = 1 := by
    rw [← eq]
    exact roots_top _
  have d (i : K) (hi : i ∈ S) : (linePoly y S i).natDegree ≤ k := by
    apply (natDegree_mul_C_le _ _).trans
    rw [roots_deg, missing_card sim inj hi]
  have c (i : K) (hi : i ∈ S) : (linePoly y S i).coeff k = eval i G := by
    rw [linePoly, coeff_mul_C, show k = (missing y S i).card from (missing_card sim inj hi).symm,
      roots_top,one_mul]
  let T := singles y S z
  have sub : T ⊆ S := filter_subset _ _
  change T.card ≤ 2*k
  rw [two_mul]
  apply descent y z (k+k) T (G*G) (fun i => linePoly y S i * linePoly y S i)
  · exact fun i hi j hj l hl => sim i (sub hi) j (sub hj) l (sub hl)
  · intro i hi j hj ne h
    exact (mem_filter.mp hi).2 (mem_image.mpr ⟨j,mem_erase.mpr ⟨ne.symm,sub hj⟩,h.symm⟩)
  · exact (natDegree_mul_le).trans (add_le_add g.le g.le)
  · rw [coeff_mul_of_natDegree_le g.le g.le,g',one_mul]
  · intro i hi
    exact natDegree_mul_le.trans (add_le_add (d i (sub hi)) (d i (sub hi)))
  · intro i hi
    rw [coeff_mul_of_natDegree_le (d i (sub hi)) (d i (sub hi)),c i (sub hi),eval_mul]
  · intro i hi
    have h : z ∈ missing y S i :=
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨nz',mem_univ _⟩,(mem_filter.mp hi).2⟩
    have hh : eval z (rootsOf (missing y S i)) = 0 := by
      rw [roots_eval]
      exact prod_eq_zero h (sub_self _)
    rw [eval_mul,linePoly,eval_mul,hh,zero_mul,zero_mul]
  · intro i hi j hj ne
    rw [eval_mul,eval_mul,lines_glue sim inj (sub hi) (sub hj) ne,neg_mul_neg]

#print axioms ArcLift.tangent_bound

end ArcLift
