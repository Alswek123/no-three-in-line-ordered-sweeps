import ArcDescent

/-! Secant products on the graph of a partially defined injection. -/
open Polynomial Finset
noncomputable section
namespace ArcLift

variable {K : Type} [Field K]

def rootsOf (S : Finset K) : K[X] := ∏ x ∈ S, (X - C x)

lemma roots_deg (S : Finset K) : (rootsOf S).natDegree = S.card := by
  unfold rootsOf
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C i)]
  simp

lemma roots_top (S : Finset K) : (rootsOf S).coeff S.card = 1 := by
  rw [← roots_deg S]
  exact (monic_prod_X_sub_C id S).coeff_natDegree

lemma roots_eval (S : Finset K) (z : K) : eval z (rootsOf S) = ∏ i ∈ S, (z-i) := by
  simp only [rootsOf,eval_prod,eval_sub,eval_X,eval_C]

variable [DecidableEq K]

lemma product_puncture (S U : Finset K) (f : K → K)
    (sub : S.image f ⊆ U) (inj : Set.InjOn f S) (a : K) (ha : a ∈ S) (z : K) :
    eval z (rootsOf (U \ S.image f)) * (∏ i ∈ S.erase a, (z-f i)) =
    ∏ t ∈ U.erase (f a), (z-t) := by
  have eq : (S.erase a).image f = (S.image f).erase (f a) := by
    ext b
    constructor
    · intro hb
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      obtain ⟨hne,h⟩ := mem_erase.mp hc
      exact mem_erase.mpr ⟨fun e => hne (inj h ha e),mem_image_of_mem f h⟩
    · intro hb
      obtain ⟨hne,h⟩ := mem_erase.mp hb
      obtain ⟨c,hc,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨c,mem_erase.mpr ⟨fun e => hne (congrArg f e),hc⟩,rfl⟩
  have eq' : U.erase (f a) \ (S.image f).erase (f a) = U \ S.image f := by
    ext b
    by_cases e : b = f a
    · simp [e,mem_image_of_mem f ha]
    · simp [e]
  have h := prod_sdiff (f := fun t => z-t) (erase_subset_erase (f a) sub)
  rw [eq',← eq,prod_image (fun i hi j hj => inj (mem_of_mem_erase hi)
    (mem_of_mem_erase hj))] at h
  rw [roots_eval]
  exact h

variable [Fintype K]

def nz (K : Type) [Field K] [DecidableEq K] [Fintype K] : Finset K :=
  univ.erase 0

lemma full_product (S : Finset K) {i : K} (hi : i ∈ S) :
    eval i (rootsOf (univ \ S)) * (∏ k ∈ S.erase i, (i-k)) =
    ∏ z ∈ nz K, z := by
  have h := product_puncture S univ id (subset_univ _) (fun _ _ _ _ e => e) i hi i
  simp only [image_id,id_eq] at h
  rw [h]
  apply prod_nbij' (fun z => i-z) (fun z => i-z)
  · exact fun z hz => mem_erase.mpr
      ⟨sub_ne_zero.mpr (mem_erase.mp hz).1.symm,mem_univ _⟩
  · intro z hz
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp hz).1 (by
      rw [sub_eq_self] at h
      exact h),mem_univ _⟩
  · intro z _; ring
  · intro z _; ring
  · intros; rfl

def missing (y : K → K) (S : Finset K) (i : K) : Finset K :=
  nz K \ (S.erase i).image (slope y i)

def linePoly (y : K → K) (S : Finset K) (i : K) : K[X] :=
  rootsOf (missing y S i) * C (eval i (rootsOf (univ \ S)))

variable {y : K → K} {S : Finset K}

omit [Fintype K] in
lemma slopes_inj (sim : Simple y S) {i : K} (hi : i ∈ S) :
    Set.InjOn (slope y i) (S.erase i) := by
  intro j hj k hk e
  obtain ⟨nj,sj⟩ := mem_erase.mp hj
  obtain ⟨nk,sk⟩ := mem_erase.mp hk
  exact by_contra fun ne => sim i hi j sj k sk nj.symm nk.symm ne e

lemma slopes_nz (inj : Set.InjOn y S) {i : K} (hi : i ∈ S) :
    (S.erase i).image (slope y i) ⊆ nz K := by
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  obtain ⟨nj,sj⟩ := mem_erase.mp hj
  exact mem_erase.mpr ⟨div_ne_zero (sub_ne_zero.mpr (fun h => nj (inj sj hi h.symm)))
    (sub_ne_zero.mpr nj.symm),mem_univ _⟩

lemma missing_card (sim : Simple y S) (inj : Set.InjOn y S) {i : K} (hi : i ∈ S) :
    (missing y S i).card = Fintype.card K - S.card := by
  rw [missing,card_sdiff (slopes_nz inj hi),card_image_of_injOn (slopes_inj sim hi)]
  have e := card_erase_add_one (mem_univ (0 : K))
  rw [card_univ] at e
  have h := card_erase_add_one hi
  unfold nz
  omega

def cross (y : K → K) (S : Finset K) (i j : K) :=
  (i-j) * ∏ k ∈ (S.erase i).erase j, ((slope y i j - slope y i k)*(i-k))

omit [Fintype K] in
lemma cross_ne (sim : Simple y S) {i j : K} (hi : i ∈ S) (hj : j ∈ S) (h : i ≠ j) :
    cross y S i j ≠ 0 := by
  refine mul_ne_zero (sub_ne_zero.mpr h) (prod_ne_zero_iff.mpr ?_)
  intro k hk
  obtain ⟨nj,hk'⟩ := mem_erase.mp hk
  obtain ⟨ni,sk⟩ := mem_erase.mp hk'
  exact mul_ne_zero (sub_ne_zero.mpr (sim i hi j hj k sk h ni.symm nj.symm))
    (sub_ne_zero.mpr ni.symm)

omit [Fintype K] in
omit [Fintype K] in
lemma cross_neg (y : K → K) (S : Finset K) {i j : K} (h : i ≠ j) :
    cross y S j i = -cross y S i j := by
  unfold cross
  rw [slope_flip y i j,erase_right_comm,← neg_sub i j,neg_mul]
  congr 2
  refine prod_congr rfl ?_
  intro k hk
  obtain ⟨nj,hk'⟩ := mem_erase.mp hk
  exact (congruent y (mem_erase.mp hk').1.symm nj.symm h).symm

lemma product_identity (sim : Simple y S) (inj : Set.InjOn y S)
    {i j : K} (hi : i ∈ S) (hj : j ∈ S) (h : i ≠ j) :
    eval (slope y i j) (linePoly y S i) * cross y S i j =
      (∏ t ∈ (nz K).erase (slope y i j), (slope y i j-t)) * ∏ z ∈ nz K, z := by
  have hj' := mem_erase.mpr ⟨h.symm, hj⟩
  have hp := product_puncture (S.erase i) (nz K) (slope y i)
    (slopes_nz inj hi) (slopes_inj sim hi) j hj' (slope y i j)
  rw [← hp,← full_product S hi,← prod_erase_mul (S.erase i) (fun k => i-k) hj']
  rw [linePoly,eval_mul,eval_C,missing,cross,prod_mul_distrib]
  ring

lemma lines_glue (sim : Simple y S) (inj : Set.InjOn y S)
    {i j : K} (hi : i ∈ S) (hj : j ∈ S) (h : i ≠ j) :
    eval (slope y i j) (linePoly y S i) = -eval (slope y i j) (linePoly y S j) := by
  have h1 := product_identity sim inj hi hj h
  have h2 := product_identity sim inj hj hi h.symm
  rw [slope_flip y i j,cross_neg y S h,mul_neg,← neg_mul] at h2
  exact mul_right_cancel₀ (cross_ne sim hi hj h) (h1.trans h2.symm)

end ArcLift
