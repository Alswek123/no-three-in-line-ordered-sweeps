import Guards
namespace Heil
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
variable {V : Type} [DecidableEq V]

namespace Plan
variable {d : Plan V} {s z : Book V} {i : V} {b : Bool}

variable [Fintype V] {J : Type}
def Z (d : Plan V) (v : V) (z : d.End) := z.val.q d.m v / d.m
lemma Zpos (d : Plan V) (v : V) (z : d.End) : 0 ≤ d.Z v z :=
  div_nonneg (Book.weight_nonneg d.pos.le _ _ _) d.pos.le

def withRoot (v : V) (t : J → Tag V) : Option J → Tag V
  | none => ⟨v,∅,false⟩
  | some j => t j

def extra (S : Finset J) := insert (none : Option J) (S.image some)

omit [Fintype V] [DecidableEq V] in
lemma extra_size (S : Finset J) : (extra S).card = S.card + 1 := by
  simp [extra,card_image_of_injective _ (show Function.Injective (@some J) from Option.some_injective _)]

omit [Fintype V] [DecidableEq V] in
lemma extra_mem {j : J} {S : Finset J} : some j ∈ extra S ↔ j ∈ S := by
  simp [extra]

omit [Fintype V] [DecidableEq V] in
lemma extra_inj {v : V} {t : J → Tag V} {S : Finset J}
    (inj : Set.InjOn (fun j => (t j).site) ↑S)
    (ne : ∀ j ∈ S, (t j).site ≠ v) :
    Set.InjOn (fun j => (withRoot v t j).site) ↑(extra S) := by
  rintro (_|j) hj (_|k) hk e
  · rfl
  · exact False.elim (ne k (extra_mem.mp hk) e.symm)
  · exact False.elim (ne j (extra_mem.mp hj) e)
  · exact congrArg some (inj (extra_mem.mp hj) (extra_mem.mp hk) e)

omit [Fintype V] [DecidableEq V] in
lemma charge_cap (s : Book V) (t : J → Tag V) (S : Finset J)
    {K : ℕ} (hk : S.card ≤ K) {r : ℝ} (hr : 0 ≤ r)
    (cap : ∀ j ∈ S, ∀ k ∈ S, j ≠ k →
      s.joint (t j).site (t k).site (t j).omitSet (t k).omitSet ≤ r) :
    s.charge t S ≤ K^2 * r := by
  apply le_trans (b := ∑ _j ∈ S.offDiag, r)
  · apply sum_le_sum
    intro u hu
    obtain ⟨a,b,c⟩ := mem_offDiag.mp hu
    exact cap _ a _ b c
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hr
  rw [offDiag_card, pow_two]
  exact_mod_cast (Nat.sub_le _ _).trans (Nat.mul_le_mul hk hk)

variable {E : (d.End → ℝ) → ℝ}

theorem tilted (P : Average d.Reach d.m zeroBook E) {v : V}
    (t : J → Tag V) (S : Finset J)
    (inj : Set.InjOn (fun j => (t j).site) ↑S)
    (ne : ∀ j ∈ S, (t j).site ≠ v)
    (mask : ∀ j ∈ S, (t j).win → (t j).omitSet = ∅)
    {K : ℕ} (hk : S.card + 1 ≤ K) {r : ℝ} (hr : 0 ≤ r)
    {C : ℝ} (hC : Real.exp ((K:ℝ)^2 * r) ≤ C)
    (cap : ∀ z : d.End, ∀ j ∈ extra S, ∀ k ∈ extra S, j ≠ k →
      let a := withRoot v t j
      let b := withRoot v t k
      z.val.joint a.site b.site a.omitSet b.omitSet ≤ r)
    {f : J → d.End → ℝ} (nn : ∀ j z, 0 ≤ f j z)
    (up : ∀ j z, f j z ≤ z.val.view d.m (t j)) :
    E (fun z => d.Z v z * ∏ j ∈ S, f j z) ≤ d.m ^ S.card * C := by
  have ma : ∀ j ∈ extra S, (withRoot v t j).win → (withRoot v t j).omitSet = ∅ := by
    rintro (_|j) hj
    · simp [withRoot]
    · exact mask j (extra_mem.mp hj)
  have g := P.joint d.pos.le (withRoot v t) (extra S) (extra_inj inj ne) ma
    (fun z => charge_cap (K:=K) _ _ _ (by simpa only [extra_size] using hk) hr (cap z))
  have iden (z : d.End) :
      z.val.bundle d.m (withRoot v t) (extra S) =
        z.val.q d.m v * ∏ j ∈ S, z.val.view d.m (t j) := by
    rw [Book.bundle,extra,prod_insert (by simp),prod_image (Option.some_injective _).injOn]
    simp [withRoot,Book.view,Book.q]
  simp_rw [iden, extra_size, pow_succ d.m] at g
  apply le_of_mul_le_mul_left _ d.pos
  rw [← P.scale]
  apply le_trans (b:=E (fun z => z.val.q d.m v * ∏ j ∈ S, z.val.view d.m (t j)))
  · apply P.mono
    intro z
    rw [Z,← mul_assoc, mul_div_cancel₀ _ d.pos.ne']
    exact mul_le_mul_of_nonneg_left (prod_le_prod (fun j _ => nn j z)
      (fun j _ => up j z)) (Book.weight_nonneg d.pos.le _ _ _)
  · apply g.trans
    rw [mul_comm (d.m ^ _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC (pow_nonneg d.pos.le _)) d.pos.le

end Plan

end
end Heil
