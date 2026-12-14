import Problem
import Checkerboard

/-! The unscaled line labels in the original problem and the indices
used in the rounding proof define exactly the same feasible set. -/
open Board.Grid
namespace Prellberg
noncomputable section

theorem cells_eq (n : ℕ) {e : ℤ} (he : e=0 ∨ e=1) :
    cells n e = sites n e := by
  ext p
  simp only [cells,sites,Finset.mem_filter]
  apply and_congr_right
  intro _
  omega

theorem reindex {X : Type} [Fintype X] (g : X → ℤ) (w : X → ℝ) (e : ℤ)
    (he : ∀ x, (g x-e)%2=0) :
    (∀ k, (∑ x, if g x=k then w x else 0) ≤ 2) ↔
    (∀ i, (∑ x, if (g x-e)/2=i then w x else 0) ≤ 2) := by
  constructor
  · intro h i
    refine le_trans (le_of_eq ?_) (h (2*i+e))
    apply Finset.sum_congr rfl
    intro x _
    have := he x
    split_ifs <;> first | rfl | omega
  intro h k
  by_cases hk : (k-e)%2=0
  · refine le_trans (le_of_eq ?_) (h ((k-e)/2))
    apply Finset.sum_congr rfl
    intro x _
    have := he x
    split_ifs <;> first | rfl | omega
  have u (x : X) : g x ≠ k := by have := he x; omega
  simp [u]

variable {n : ℕ} {e : ℤ}

theorem parity (x : Site n e) :
    (x.val.1+x.val.2-e)%2=0 ∧ (x.val.1-x.val.2-e)%2=0 := by
  have h := (Finset.mem_filter.mp x.property).2
  omega

theorem charges_eq (he : e=0 ∨ e=1) (w : ℤ × ℤ → ℝ) (v : Site n e → ℝ)
    (h : ∀ x : Site n e, w x.val = v x) (f : ℤ × ℤ → ℤ) (i : ℤ) :
    (∑ p ∈ cells n e, if f p=i then w p else 0) =
      ∑ p : Site n e, if f p.val=i then v p else 0 := by
  rw [cells_eq _ he,← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro x _
  rw [h x]

theorem unscaled (he : e=0 ∨ e=1) (w : ℤ × ℤ → ℝ) (v : Site n e → ℝ)
    (h : ∀ x : Site n e, w x.val = v x) : feasible n e w ↔ Pack v := by
  have a : (∀ p ∈ cells n e, 0 ≤ w p) ↔ ∀ p, 0 ≤ v p := by
    rw [cells_eq _ he]
    constructor
    · intro u q
      rw [← h]
      exact u q q.property
    intro u q hq
    exact (h ⟨q,hq⟩).symm ▸ u ⟨q,hq⟩
  have b (i : ℤ) : (∑ p ∈ cells n e, if p.1=i then w p else 0) = load v 0 i :=
    charges_eq he w v h Prod.fst i
  have c (i : ℤ) : (∑ p ∈ cells n e, if p.2=i then w p else 0) = load v 1 i :=
    charges_eq he w v h Prod.snd i
  have d : (∀ k, (∑ p ∈ cells n e, if p.1+p.2=k then w p else 0) ≤ 2) ↔
      (∀ i, load v 2 i ≤ 2) := by
    simp_rw [charges_eq he w v h (fun p => p.1+p.2)]
    exact reindex (fun q : Site n e => q.val.1+q.val.2) v e fun x => (parity x).1
  have g : (∀ k, (∑ p ∈ cells n e, if p.1-p.2=k then w p else 0) ≤ 2) ↔
      (∀ i, load v 3 i ≤ 2) := by
    simp_rw [charges_eq he w v h (fun p => p.1-p.2)]
    exact reindex (fun q : Site n e => q.val.1-q.val.2) v e fun x => (parity x).2
  unfold feasible Pack
  simp_rw [a,b,c,d,g]
  constructor
  · rintro ⟨nn,b₁,b₂,b₃,b₄⟩
    refine ⟨nn,fun r => ?_⟩
    rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl
    · exact b₁
    · exact b₂
    · exact b₃
    · exact b₄
  rintro ⟨nn,hv⟩
  exact ⟨nn,hv 0,hv 1,hv 2,hv 3⟩

theorem values_eq (n : ℕ) (he : e=0 ∨ e=1) : attainable n e = values n e := by
  ext x
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨fun p => w p.val,(unscaled he w _ (fun _ => rfl)).mp hw,?_⟩
    rw [cells_eq _ he]
    exact Finset.sum_coe_sort _ w
  rintro ⟨v,hv,rfl⟩
  let w := fun q => if hq : q ∈ sites n e then v ⟨q,hq⟩ else 0
  have eq (q : Site n e) : w q.val = v q := by simp [w,q.property]
  refine ⟨w,(unscaled he w v eq).mpr hv,?_⟩
  rw [cells_eq _ he,← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun q _ => eq q

theorem lp_eq (n : ℕ) (he : e=0 ∨ e=1) : Lmono n e = optimum n e := by
  rw [Lmono,values_eq n he]
  rfl
end
end Prellberg
