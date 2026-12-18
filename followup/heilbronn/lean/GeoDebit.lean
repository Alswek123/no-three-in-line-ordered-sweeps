import Deleted
import Tilt
import MomLine

namespace Heil.Plan
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
variable {V : Type} [DecidableEq V] [Fintype V] {d : Plan V} {v : V}
variable {L S : Finset V} {E : (d.End → ℝ) → ℝ}

/-- The pairwise expenditure needed for the deleted-line moment. -/
def LineJoint (d : Plan V) (v : V) (L : Finset V) : Prop :=
  ∀ u ∈ L, ∀ w ∈ L, u ≠ w → ∀ z : d.End,
    z.val.joint u w (if u=v then ∅ else L) (if w=v then ∅ else L) ≤ 4*d.δ

omit [Fintype V] [DecidableEq V] in
lemma geo_exp_cap (hd : d.δ = 1/10^10) :
    Real.exp ((↑(2001:ℕ):ℝ)^2 * (4*d.δ)) ≤ 2 := by
  rw [hd]
  apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
  norm_num

lemma debit_range_end (d : Plan V) (L : Finset V) (j : V) (z : d.End) :
    0 ≤ d.debitAt z.val L j ∧ d.debitAt z.val L j ≤ d.β :=
  debit_range z.property.1 L (j:=j) (by rw [z.property.2]; exact mem_univ _)

theorem debit_joint (P : Average d.Reach d.m zeroBook E) (hd : d.δ = 1/10^10)
    (hv : v ∈ L) (cap : d.LineJoint v L) (hs : S ⊆ L.erase v) (hk : S.card ≤ 2000) :
    E (fun z => d.Z v z * ∏ j ∈ S, d.debitAt z.val L j) ≤ d.m ^ S.card * 2 := by
  let t : V → Tag V := fun j => ⟨j,L,false⟩
  have inj : Set.InjOn (fun j => (t j).site) ↑S := Function.injective_id.injOn
  have ne : ∀ j ∈ S, (t j).site ≠ v := fun _ h => (mem_erase.mp (hs h)).1
  have mark : ∀ j ∈ S, (t j).win → (t j).omitSet = ∅ := by simp [t]
  have tag : ∀ j ∈ extra S,
      (withRoot v t j).site ∈ L ∧
      (withRoot v t j).omitSet = if (withRoot v t j).site = v then ∅ else L := by
    rintro (_|j) hj
    · simp [withRoot,hv]
    · have e := mem_erase.mp (hs (extra_mem.mp hj))
      simp [withRoot,t,e.1,e.2]
  refine tilted (v:=v) (f:=fun j z => d.debitAt z.val L j) P t S inj ne mark
    (Nat.succ_le_succ hk) (by rw [hd]; positivity : 0 ≤ 4*d.δ) (geo_exp_cap hd) ?_
    (fun j z => (debit_range_end d L j z).1) ?_
  · intro z j hj k hk' hjk
    dsimp only
    have a := tag j hj
    have b := tag k hk'
    rw [a.2,b.2]
    exact cap _ a.1 _ b.1 (fun e => hjk (extra_inj inj ne hj hk' e)) z
  · intro j z
    simp only [t, Book.view, Bool.false_eq_true,false_and, if_false]
    unfold debitAt
    split
    · exact le_rfl
    · exact Book.weight_nonneg d.pos.le _ _ _

theorem debit_loss (P : Average d.Reach d.m zeroBook E) (hd : d.δ = 1/10^10)
    (hv : v ∈ L) (cap : d.LineJoint v L)
    {θ : ℝ} (ht : 0 < θ) {K : ℕ} (hk : K ≤ 2000)
    (t : θ ≤ 1 - Real.exp (-d.cap L) - d.β) :
    E (fun z => if d.cap L < z.val.total L then d.Z v z else 0) ≤
      2*(((L.card:ℝ)*d.m+(K:ℝ)*d.β)/θ)^K := by
  have hb := d.pos.le.trans d.start
  have aux (z : d.End) : (if d.cap L < z.val.total L then d.Z v z else 0) ≤ d.Z v z := by
    split
    · exact le_rfl
    · exact d.Zpos _ z
  have detect' : ∀ z : d.End, 0 < (if d.cap L < z.val.total L then d.Z v z else 0) →
      θ ≤ ∑ j ∈ L.erase v, d.debitAt z.val L j := by
    intro z h
    split at h
    · rename_i hz
      apply le_trans _ (detect z L v)
      exact t.trans (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hz.le)) 1
        |> fun a => sub_le_sub_right a d.β)
    · exact False.elim ((lt_irrefl _) h)
  have joint := fun (s : Finset V) (hs : s ⊆ L.erase v) (hc : s.card ≤ K) =>
    debit_joint P hd hv cap hs (hc.trans hk)
  apply (Mom.line_retirement (K:=K) (L:=L.erase v) (Y:=fun j z => d.debitAt z.val L j)
    P.toPositive (d.Zpos v) d.pos.le hb (by norm_num : (0:ℝ) ≤ 2)
    (fun j z => (debit_range_end d L j z).1) (fun j z => (debit_range_end d L j z).2)
    joint ht aux detect').trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hm := d.pos
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) hm.le) le_rfl) ht.le) _

end
end Heil.Plan
