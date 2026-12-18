import Discount
namespace Heil
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {V : Type} [DecidableEq V]

structure Tag (V : Type) where
  site : V
  omitSet : Finset V := ∅
  win : Bool := false

namespace Book
def view (s : Book V) (m : ℝ) (t : Tag V) :=
  if t.win ∧ t.site ∈ s.used then s.X t.site else s.weight m t.site t.omitSet

def charge (s : Book V) {J : Type} (t : J → Tag V) (S : Finset J) :=
  ∑ u ∈ S.offDiag, s.joint (t u.1).site (t u.2).site (t u.1).omitSet (t u.2).omitSet

def bundle (s : Book V) (m : ℝ) {J : Type} (t : J → Tag V) (S : Finset J) :=
  ∏ j ∈ S, s.view m (t j)

def disc (s : Book V) (m : ℝ) {J : Type} (t : J → Tag V) (S : Finset J) :=
  s.bundle m t S * Real.exp (-s.charge t S)

variable {J : Type} {s : Book V} {i : V} {m p : ℝ} {a : V → Prop}

lemma view_pos (hm : 0 ≤ m) (s : Book V) (t : Tag V) : 0 ≤ s.view m t := by
  unfold view
  split
  · unfold X; split <;> norm_num
  · apply weight_nonneg hm


lemma bundle_pos (hm : 0 ≤ m) (s : Book V) (t : J → Tag V) (S : Finset J) :
    0 ≤ s.bundle m t S := prod_nonneg fun _ _ => view_pos hm _ _

def affected (i : V) (a : V → Prop) (t : Tag V) : Prop := a t.site ∧ i ∉ t.omitSet

lemma put_view (hi : i ∉ s.used) (ha : ∀ v ∈ s.used, ¬ a v)
    (b : Bool) (t : Tag V) (h : ¬(t.win ∧ t.site = i)) :
    (s.put i p a b).view m t = s.view m t * fac p b (affected i a t) := by
  unfold view
  by_cases hc : t.win ∧ t.site ∈ s.used
  · have e : t.site ≠ i := fun x => h ⟨hc.1,x⟩
    have f := ha _ hc.2
    simp [put,X,hc.1,hc.2,Function.update_of_ne e,affected,fac,f]
  · have h' : ¬(t.win ∧ t.site ∈ (s.put i p a b).used) := by
      simp only [put, mem_insert]
      tauto
    rw [if_neg h',if_neg hc,put_weight hi]
    rfl

lemma put_charge (hi : i ∉ s.used) (b : Bool) (t : J → Tag V) (S : Finset J) :
    (s.put i p a b).charge t S = s.charge t S + debit S (fun j => affected i a (t j)) p := by
  unfold charge debit
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  rw [put_joint hi]
  unfold affected
  congr 2

lemma put_bundle (hi : i ∉ s.used) (ha : ∀ v ∈ s.used, ¬ a v)
    (b : Bool) (t : J → Tag V) (S : Finset J)
    (h : ∀ j ∈ S, ¬((t j).win ∧ (t j).site = i)) :
    (s.put i p a b).bundle m t S =
      s.bundle m t S * ∏ j ∈ S, fac p b (affected i a (t j)) := by
  unfold bundle
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j hj => put_view hi ha b _ (h j hj)

lemma bundle_step (hi : i ∉ s.used) (ha : ∀ v ∈ s.used, ¬ a v)
    (hm : 0 ≤ m) (hp : 0 ≤ p) (hu : p ≤ 1/20) (hq : p ≤ s.q m i)
    (t : J → Tag V) (S : Finset J)
    (inj : Set.InjOn (fun j => (t j).site) ↑S)
    (mask : ∀ j ∈ S, (t j).win → (t j).omitSet = ∅) :
    p * (s.put i p a true).bundle m t S + (1-p) * (s.put i p a false).bundle m t S ≤
      s.bundle m t S * Real.exp (debit S (fun j => affected i a (t j)) p) := by
  classical
  by_cases h : ∃ j ∈ S, (t j).win ∧ (t j).site = i
  · obtain ⟨j,hj,w,e⟩ := h
    have hv (b : Bool) : (s.put i p a b).view m (t j) = if b then 1 else 0 := by
      simp [view, w, e, put, X]
    have hv' : s.view m (t j) = s.q m i := by
      simp [view,e,hi,mask j hj w,q]
    have nh : ∀ k ∈ S.erase j, ¬((t k).win ∧ (t k).site = i) := by
      intro k hk g
      obtain ⟨ne,mem⟩ := mem_erase.mp hk
      exact ne (inj mem hj (g.2.trans e.symm))
    have sub : (s.put i p a true).bundle m t (S.erase j) ≤ s.bundle m t (S.erase j) := by
      rw [put_bundle hi ha _ _ _ nh]
      apply mul_le_of_le_one_right (bundle_pos hm _ _ _)
      apply prod_le_one
      · intro k _; unfold fac; split <;> simp
      · intro k _; unfold fac; split <;> simp
    have rem (z : Book V) : z.bundle m t S = z.view m (t j) * z.bundle m t (S.erase j) :=
      (mul_prod_erase _ _ hj).symm
    apply le_trans _ (le_mul_of_one_le_right (bundle_pos hm _ _ _)
      (Real.one_le_exp (debit_pos _ _ hp hu)))
    rw [rem,rem (s.put i p a false),rem s,hv,hv,hv']
    simp only [if_true, Bool.false_eq_true, if_false, one_mul, zero_mul, mul_zero, add_zero]
    exact mul_le_mul hq sub (bundle_pos hm _ _ _) (hp.trans hq)
  · push_neg at h
    have nh : ∀ j ∈ S, ¬((t j).win ∧ (t j).site = i) := fun j hj g => h j hj g.1 g.2
    rw [put_bundle hi ha _ _ _ nh, put_bundle hi ha _ _ _ nh,
        mul_left_comm p, mul_left_comm (1-p), ← mul_add]
    exact mul_le_mul_of_nonneg_left (fac_drift _ _ hp hu) (bundle_pos hm _ _ _)

lemma disc_step (hi : i ∉ s.used) (ha : ∀ v ∈ s.used, ¬ a v)
    (hm : 0 ≤ m) (hp : 0 ≤ p) (hu : p ≤ 1/20) (hq : p ≤ s.q m i)
    (t : J → Tag V) (S : Finset J)
    (inj : Set.InjOn (fun j => (t j).site) ↑S)
    (mask : ∀ j ∈ S, (t j).win → (t j).omitSet = ∅) :
    p * (s.put i p a true).disc m t S + (1-p) * (s.put i p a false).disc m t S ≤
      s.disc m t S := by
  unfold disc
  rw [put_charge hi, put_charge hi, ← mul_assoc, ← mul_assoc (1-p), ← add_mul]
  apply (mul_le_mul_of_nonneg_right (bundle_step hi ha hm hp hu hq t S inj mask)
    (Real.exp_pos _).le).trans
  rw [mul_assoc, ← Real.exp_add, show ∀ x y : ℝ, y + -(x+y) = -x by intros; ring]

end Book

end
end Heil
