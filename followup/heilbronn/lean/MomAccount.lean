import MomTicket

namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
variable {Ω V : Type*} [DecidableEq V] {X Y : V → Ω → ℝ} {m β : ℝ}

def offered (W : V → Finset V) (short : V → Prop) (i : V) :=
  choices i (W i) (short i)

def side (f : V → ℝ) (W : V → Finset V) (short : V → Prop) (i : V) :=
  (if short i then 1 else 0) + ∑ r ∈ W i, f r

def account (I : Finset V) (U W : V → Finset V) (p q : V → Prop)
    (X Y : V → Ω → ℝ) (ω : Ω) :=
  ∑ i ∈ I, Y i ω * (side (fun j => X j ω) U p i * side (fun j => X j ω) W q i)

omit [DecidableEq V] in
lemma side_pos {f : V → ℝ} (hf : ∀ j, 0 ≤ f j) (W : V → Finset V) (p : V → Prop) (i : V) :
    0 ≤ side f W p i := by
  apply add_nonneg _ (sum_nonneg fun _ _ => hf _)
  split <;> positivity

omit [DecidableEq V] in
lemma account_pos (T : Trials X Y m β) (I : Finset V) (U W : V → Finset V)
    (p q : V → Prop) (ω : Ω) : 0 ≤ account I U W p q X Y ω :=
  sum_nonneg fun i _ => mul_nonneg (T.y0 i ω)
    (mul_nonneg (side_pos (fun j => T.x0 j ω) _ _ _) (side_pos (fun j => T.x0 j ω) _ _ _))

lemma side_sum (f : V → ℝ) {W : V → Finset V} {i : V} (hi : i ∉ W i) (p : V → Prop) :
    side f W p i = ∑ r ∈ offered W p i, optionVal f i r :=
  (choices_sum _ hi _).symm

lemma account_bound (T : Trials X Y m β) {I : Finset V} {U W : V → Finset V}
    (p q : V → Prop) (hu : ∀ i ∈ I, i ∉ U i) (hw : ∀ i ∈ I, i ∉ W i) (ω : Ω) :
    account I U W p q X Y ω ≤
      T.atoms.total (names I (offered U p) (offered W q)) tickets ω := by
  rw [account, Atoms.total, names_sum]
  apply sum_le_sum
  intro i hi
  rw [side_sum _ (hu i hi), side_sum _ (hw i hi), sum_mul, mul_sum]
  apply sum_le_sum
  intro r _
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro s _
  simp only [tickets, Trials.obs, ticket_prod]
  change Y i ω * _ ≤ Y i ω * (optionVal (fun j => X j ω) i r *
    (if s = r then 1 else optionVal (fun j => X j ω) i s))
  apply mul_le_mul_of_nonneg_left _ (T.y0 i ω)
  apply mul_le_mul_of_nonneg_left
  · split
    · unfold optionVal
      split
      · exact le_rfl
      · exact T.x1 _ _
    · exact le_rfl
  · unfold optionVal
    split
    · exact zero_le_one
    · exact T.x0 _ _

def cost (m : ℝ) (S : Finset V) (r : V) := if r ∈ S then 1 else m

lemma ticket_price (T : Trials X Y m β) (S : Finset V) (i r s : V) :
    T.atoms.price S (ticket i r s) ≤ (if i ∈ S then β else m) *
      (optionVal (cost m S) i r * optionVal (cost m S) i s +
       if s = r ∧ r ≠ i then m else 0) := by
  simp only [Atoms.price, ticket_prod]
  change (if i ∈ S then β else m) * (optionVal (cost m S) i r *
    (if s = r then 1 else optionVal (cost m S) i s)) ≤ _
  apply mul_le_mul_of_nonneg_left
  · by_cases he : s = r
    · subst s
      by_cases h : r = i
      · simp [h, optionVal]
      · by_cases h' : r ∈ S
        · simp [h, h', optionVal, cost, T.hm]
        · simp [h, h', optionVal, cost]
          nlinarith [sq_nonneg m]
    · simp [he]
  · split
    · exact T.hb
    · exact T.hm

lemma overlap_sum {i : V} {U W : V → Finset V} (hw : i ∉ W i)
    (p q : V → Prop) (m : ℝ) :
    (∑ r ∈ offered U p i, ∑ s ∈ offered W q i, if s = r ∧ r ≠ i then m else 0)
      = ((U i ∩ W i).card : ℝ) * m := by
  have he (r : V) : (∑ s ∈ offered W q i, if s = r ∧ r ≠ i then m else 0)
      = if r ∈ W i then m else 0 := by

    by_cases hr : r = i
    · simp [hr, hw]
    · unfold offered choices
      split <;> simp [hr]
  simp_rw [he]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h : (offered U p i).filter (fun r => r ∈ W i) = U i ∩ W i := by
    ext r
    by_cases hr : r = i
    · simp [hr, hw]
    · unfold offered choices
      split <;> simp [hr]
  rw [h]

end
end Heil.Mom
