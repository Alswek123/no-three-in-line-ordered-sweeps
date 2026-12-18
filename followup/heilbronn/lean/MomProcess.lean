import MomGuard
import Guards

namespace Heil.Mom
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {n B H R K : ℕ} {v w : Site n} {d : Plan (Site n)}
variable {E : (d.End → ℝ) → ℝ}

def wins (i : Site n) (z : d.End) := z.val.X i
def pays (i : Site n) (z : d.End) := z.val.pay i

lemma seen (z : d.End) (i : Site n) : i ∈ z.val.used := by rw [z.property.2]; simp

lemma scan_trials (d : Plan (Site n)) :
    Trials (wins (d := d)) pays d.m d.β := by
  constructor
  · intro i z
    unfold wins Book.X
    split <;> norm_num
  · intro i z
    unfold wins Book.X
    split <;> norm_num
  · exact fun i z => (z.property.1.bounds i (seen z i)).1
  · exact fun i z => (z.property.1.bounds i (seen z i)).2.1
  · exact d.pos.le
  · exact d.pos.le.trans d.start

def qConst (K : ℕ) := Real.exp (((K:ℝ)*3)^2 * 5)

theorem scan_joint (P : Average d.Reach d.m zeroBook E)
    (cap : ∀ z : d.End, ∀ u v, u ≠ v → z.val.joint u v ∅ ∅ ≤ 5)
    (s : Finset (Site n × Bool)) (hi : Set.InjOn (Prod.fst : Site n × Bool → Site n) ↑s)
    (hc : s.card ≤ K * 3) :
    E (fun z => ∏ j ∈ s, mixed wins pays j z) ≤ d.m ^ s.card * qConst K := by
  let tag : Site n × Bool → Tag (Site n) := fun j => ⟨j.1, ∅, j.2⟩
  have h (z : d.End) : z.val.charge tag s ≤ ((K:ℝ)*3)^2 * 5 := by
    let std := (inferInstance : DecidableEq (Site n × Bool))
    have offeq (dec : DecidableEq (Site n × Bool)) : @Finset.offDiag _ dec s = @Finset.offDiag _ std s := by
      rw [Subsingleton.elim dec std]
    unfold Book.charge
    rw [offeq]
    refine le_trans (sum_le_sum (g := fun _ => (5:ℝ)) ?_) ?_
    · intro u hu
      obtain ⟨hx, hy, hxy⟩ := mem_offDiag.mp hu
      exact cap z _ _ (fun e => hxy (hi hx hy e))
    · rw [sum_const, nsmul_eq_mul]
      have hk : s.offDiag.card ≤ (K*3)^2 := by
        rw [offDiag_card, sq]
        exact (Nat.sub_le _ _).trans (Nat.mul_le_mul hc hc)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by norm_num)
  refine le_trans ?_ (P.joint d.pos.le tag s hi (fun _ _ _ => rfl) h)
  apply P.mono
  intro z
  apply prod_le_prod
  · intro j _
    unfold mixed
    split
    · exact (scan_trials d).x0 _ _
    · exact (scan_trials d).y0 _ _
  intro j _
  simp only [Book.view, tag, seen z, and_true, mixed]
  split
  · exact le_rfl
  · exact (z.property.1.bounds _ (seen z _)).2.2

def scanSide (B H R : ℕ) (v i : Site n) (z : d.End) :=
  side z.val.X (Risk.wit B R v) (fun i => height v i ≤ H) i

lemma side_nonneg (B H R : ℕ) (v i : Site n) (z : d.End) :
    0 ≤ scanSide B H R v i z :=
  side_pos (fun j => (scan_trials d).x0 j z) _ _ _

lemma side_one (z : d.End) {i v : Site n}
    (h : height v i ≤ H ∨ ∃ r ∈ Risk.wit B R v i, z.val.hit r) :
    1 ≤ scanSide B H R v i z := by
  have hp (j : Site n) (_ : j ∈ Risk.wit B R v i) : 0 ≤ z.val.X j := (scan_trials d).x0 j z
  unfold scanSide side
  rcases h with h|⟨r, hr, he⟩
  · rw [if_pos h]
    exact le_add_of_nonneg_right (sum_nonneg hp)
  · apply le_add_of_nonneg_of_le
    · split <;> norm_num
    · simpa only [Book.X, he, if_true] using single_le_sum hp hr

theorem cross_account
    (off : ∀ v w i, d.off v w i → i ∉ line v w)
    (aim : ∀ z : d.End, ∀ i v, z.val.aim i v →
      height v i ≤ H ∨ ∃ r ∈ Risk.wit B R v i, z.val.hit r)
    (z : d.End) (v w : Site n) :
    z.val.cross d v w ≤ 11/10 * dualAccount B H R v w wins pays z := by
  let I := univ \ line v w
  let T := (z.val.used.filter fun i => d.off v w i ∧ z.val.aim i v ∧ z.val.aim i w)
  have hsub : T ⊆ I := fun i hi => mem_sdiff.mpr
    ⟨mem_univ _, off v w i (mem_filter.mp hi).2.1⟩
  let f := fun i => z.val.pay i * (scanSide B H R v i z * scanSide B H R w i z)
  have hf (i : Site n) : 0 ≤ f i := mul_nonneg ((scan_trials d).y0 i z)
    (mul_nonneg (side_nonneg _ _ _ _ _ _) (side_nonneg _ _ _ _ _ _))
  rw [Book.cross, ← sum_filter]
  change (∑ i ∈ T, fee (z.val.pay i)) ≤ 11/10 * ∑ i ∈ I, f i
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_)
    (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => mul_nonneg (by norm_num) (hf i)))
  intro i hi
  obtain ⟨hj, _, hv, hw⟩ := mem_filter.mp hi
  apply (z.property.1.fees i hj).2.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_mul_of_one_le_right ((scan_trials d).y0 i z)
  exact one_le_mul_of_one_le_of_one_le (side_one z (aim z i v hv)) (side_one z (aim z i w hw))

end
end Heil.Mom
