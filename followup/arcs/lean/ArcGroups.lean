import ArcNumeric
import ArcTangents

/-! Combining the two projections while paying once for a heavy isolated block. -/
open Finset
noncomputable section
namespace ArcLift

variable {K : Type} [Field K] [DecidableEq K]

def diagonal (y : K → K) (z i : K) := y i - z*i
def fiber {α β : Type} [DecidableEq β] (S : Finset α) (g : α → β) (t : β) :=
  S.filter fun a => g a = t

omit [DecidableEq K] in
lemma diagonal_eq {y : K → K} {z i j : K} (ne : i ≠ j) :
    diagonal y z i = diagonal y z j ↔ slope y i j = z := by
  unfold diagonal slope
  rw [div_eq_iff (sub_ne_zero.mpr ne)]
  constructor <;> intro e <;> linear_combination e

variable {S : Finset K} {y : K → K} {z : K}

lemma is_alone {t i : K} (hi : i ∈ fiber S (diagonal y z) t) :
    i ∈ singles y S z ↔ (fiber S (diagonal y z) t).card = 1 := by
  have hi' := mem_filter.mp hi
  rw [singles,mem_filter,and_iff_right hi'.1]
  constructor
  · intro he
    apply card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    rw [mem_singleton]
    constructor
    · intro hj
      by_contra ne
      apply he
      have hj' := mem_filter.mp hj
      exact mem_image.mpr ⟨j,mem_erase.mpr ⟨ne,hj'.1⟩,
        (diagonal_eq (Ne.symm ne)).mp (hi'.2.trans hj'.2.symm)⟩
    · rintro rfl
      exact hi
  · intro he hh
    obtain ⟨j,hj,ej⟩ := mem_image.mp hh
    obtain ⟨ne,sj⟩ := mem_erase.mp hj
    have bj : j ∈ fiber S (diagonal y z) t :=
      mem_filter.mpr ⟨sj,((diagonal_eq (Ne.symm ne)).mpr ej).symm.trans hi'.2⟩
    obtain ⟨a,ha⟩ := card_eq_one.mp he
    rw [ha,mem_singleton] at hi bj
    exact ne (bj.trans hi.symm)

def cost (a x w : ℝ) := 3*a^2*x-w-a^3
def contribution (T : Finset K) (L W : K → ℝ) (a : ℝ) (i : K) :=
  if i ∈ T then 0 else cost a (L i) (W i)

def Projected (S : Finset K) (y : K → K) (z : K) (L W : K → ℝ) : Prop :=
  ∀ t : K, (∑ i ∈ fiber S (diagonal y z) t, L i)^3 ≤
    ∑ i ∈ fiber S (diagonal y z) t, W i

lemma pair_account [Fintype K] {L W : K → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hn : ∀ i ∈ S, 0 ≤ L i) (proj : Projected S y z L W) :
    (∑ i ∈ S, contribution (singles y S z) L W a i) ≤ 0 := by
  rw [← sum_fiberwise S (diagonal y z)]
  apply sum_nonpos
  intro t _
  let U := fiber S (diagonal y z) t
  change (∑ i ∈ U, contribution (singles y S z) L W a i) ≤ 0
  by_cases h : U.card = 1
  · apply sum_nonpos
    intro i hi
    rw [contribution,if_pos ((is_alone hi).mpr h)]
  rcases U.eq_empty_or_nonempty with e|ne
  · rw [e,sum_empty]
  have large : (2:ℝ) ≤ U.card := by
    have pos := card_pos.mpr ne
    exact_mod_cast (show 2 ≤ U.card by omega)
  have eq : (∑ i ∈ U, contribution (singles y S z) L W a i) =
      ∑ i ∈ U, (3*a^2*L i-W i-a^3) := by
    refine sum_congr rfl ?_
    intro i hi
    rw [contribution,if_neg (fun e => h ((is_alone hi).mp e)),cost]
  have h0 : 0 ≤ ∑ i ∈ U, L i := sum_nonneg (fun i hi => hn i (mem_filter.mp hi).1)
  have lb : (∑ i ∈ U, L i)^3 ≤ ∑ i ∈ U, W i := proj t
  have pw : 0 ≤ a^3 := by positivity
  rw [eq,sum_sub_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right large pw,cube_tangent _ a h0 ha,lb]

def flag (T : Finset K) (i : K) : ℝ := if i ∈ T then 1 else 0
def excess (T U : Finset K) (L : K → ℝ) (q : ℝ) (i : K) : ℝ :=
  if 2*q < L i ∧ (i ∈ T ∨ i ∈ U) then 1 else 0

omit [Field K] in
lemma flag_sum {T : Finset K} (sub : T ⊆ S) :
    (∑ i ∈ S, flag T i) = (T.card:ℝ) := by
  have h : S.filter (fun i => i ∈ T) = T := by
    ext i
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun e => sub e
  simp only [flag,← sum_filter,h,sum_const,nsmul_eq_mul,mul_one]

lemma lone {q r x w : ℝ} (hq : 6 ≤ q) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hx : 0 ≤ x) (hi : x ≤ 2*q+2) (hw : x^3 ≤ w) :
    let a := scale (q+r)
    cost a x w ≤ pay a (2*q)-a^3+(if 2*q < x then fee a q else 0) := by
  dsimp only
  have ha := (price_signs hq hr hu).1
  unfold cost
  split
  next h =>
    have t := pay_mono hx hi ha
    unfold fee pay at *
    linarith only [hw,t]
  next h =>
    have t := pay_mono hx (le_of_not_gt h) (by linarith : 2*q ≤ scale (q+r))
    unfold pay at *
    linarith only [hw,t]

omit [Field K] in
lemma local_account (T U : Finset K) (L W V : K → ℝ) (i : K)
    {q r : ℝ} (hq : 6 ≤ q) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hx : 0 ≤ L i) (hi : L i ≤ 2*q+2)
    (hw : (L i)^3 ≤ W i) (hv : (L i)^3 ≤ V i)
    (both : 4*(L i)^3-8*L i ≤ W i+V i) :
    let a := scale (q+r)
    cost a (L i) (W i)+cost a (L i) (V i) ≤
      contribution T L W a i+contribution U L V a i+
      (pay a (2*q)-a^3)*(flag T i+flag U i)+fee a q*excess T U L q i := by
  dsimp only
  have C := (price_signs hq hr hu).2.2.1
  have s := lone hq hr hu hx hi hw
  have t := lone hq hr hu hx hi hv
  dsimp only at s t
  by_cases big : 2*q < L i
  · rw [if_pos big] at s t
    have u := heavy hq hr hu big.le hi
    dsimp only at u
    by_cases et : i ∈ T
    · by_cases eu : i ∈ U
      · simp only [flag,excess,contribution,big,et,eu,or_self,and_self,if_true,cost]
        linarith only [both,C,u]
      · simp [flag,excess,contribution,big,et,eu]
        linarith only [s]
    · by_cases eu : i ∈ U
      · simp [flag,excess,contribution,big,et,eu]
        linarith only [t]
      · simp [flag,excess,contribution,big,et,eu]
  · rw [if_neg big] at s t
    by_cases et : i ∈ T <;> by_cases eu : i ∈ U <;>
      simp [flag,excess,contribution,big,et,eu] <;> linarith only [s,t]

end ArcLift
