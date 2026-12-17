import BalanceLaw
import BalanceGeometry
import BalanceCost
import BalanceTriple
import BalanceCap

namespace Balance
open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000


variable {ι α : Type} [DecidableEq ι] [Fintype ι] [Fintype α]

def ind (s : Finset ι) (i : ι) : ℚ := if i ∈ s then 1 else 0

def row (l h : α → Finset ι) (θ : ℚ) (a : α) (i : ι) :=
  (1-θ)*ind (l a) i + θ*ind (h a) i

theorem ind_total (s : Finset ι) : ∑ i, ind s i = (s.card : ℚ) := by
  unfold ind
  rw [← sum_filter]
  simp

omit [Fintype α] in
theorem row_total {l h : α → Finset ι} (θ : ℚ) {k : ℕ}
    (hl : ∀ a, (l a).card = k) (hh : ∀ a, (h a).card = k+1) (a : α) :
    ∑ i, row l h θ a i = (k:ℚ)+θ := by
  unfold row
  rw [sum_add_distrib,← mul_sum,← mul_sum,ind_total,ind_total,hl,hh,Nat.cast_add,
    Nat.cast_one]
  ring

/-- A set-valued convex combination. The predicate P may impose
    no-three-in-line, a prescribed colour and simultaneous box bounds. -/
def SetLaw (P : Finset ι → Prop) (m : ι → ℚ) (k : ℕ) (θ : ℚ) : Prop :=
  ∃ w : Finset ι → ℚ, (∀ s, 0 ≤ w s) ∧ (∑ s, w s) = 1 ∧
    (∀ s, w s ≠ 0 → P s ∧ (s.card = k ∨ s.card = k+1)) ∧
    (∀ i, ∑ s, w s * ind s i = m i) ∧
    (∑ s, if s.card = k+1 then w s else 0) = θ

def pointMass (S : Finset ι) (T : Finset ι) : ℚ := if T = S then 1 else 0

theorem mass_apply (S : Finset ι) (f : Finset ι → ℚ) (c : ℚ) :
    (∑ T, (c*pointMass S T)*f T) = c*f S := by
  simp [pointMass,mul_ite,ite_mul]

theorem row_law {l h : α → Finset ι} {θ : ℚ} {k : ℕ}
    {P : Finset ι → Prop} {m : ι → ℚ} {z : α → ℚ}
    (pl : ∀ a, P (l a)) (ph : ∀ a, P (h a))
    (hl : ∀ a, (l a).card = k) (hh : ∀ a, (h a).card = k+1)
    (lo : 0 ≤ θ) (hi : θ ≤ 1)
    (hz : ∀ a, 0 ≤ z a) (hs : (∑ a, z a) = 1)
    (he : ∀ i, (∑ a, z a * row l h θ a i) = m i) :
    SetLaw P m k θ := by
  let w := fun T => ∑ a, (z a*(1-θ) * pointMass (l a) T + z a*θ * pointMass (h a) T)
  have eq : ∀ f : Finset ι → ℚ, (∑ T, w T * f T) =
      ∑ a, z a * ((1-θ)*f (l a) + θ*f (h a)) := by
    intro f
    unfold w
    simp_rw [sum_mul,add_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_add_distrib,mass_apply,mass_apply]
    ring
  refine ⟨w,?_,?_,?_,?_,?_⟩
  · intro T
    apply sum_nonneg
    intro a _
    have pn : ∀ S : Finset ι, 0 ≤ pointMass S T := by
      intro S
      unfold pointMass
      split <;> norm_num
    exact add_nonneg (mul_nonneg (mul_nonneg (hz a) (sub_nonneg.mpr hi)) (pn _))
      (mul_nonneg (mul_nonneg (hz a) lo) (pn _))
  · have e := eq (fun _ => 1)
    simpa [hs] using e
  · intro T hn
    by_contra ht
    apply hn
    apply sum_eq_zero
    intro a _
    have u : T ≠ l a := fun e => ht (e.symm ▸ And.intro (pl a) (Or.inl (hl a)))
    have v : T ≠ h a := fun e => ht (e.symm ▸ And.intro (ph a) (Or.inr (hh a)))
    simp [pointMass,u,v]
  · intro i
    exact (eq (fun S => ind S i)).trans (he i)
  · have e := eq (fun S => if S.card = k+1 then 1 else 0)
    simp only [hl,hh,Nat.succ_ne_self,if_true,mul_ite,mul_one,mul_zero,zero_add,
      ← sum_mul,hs,one_mul] at e
    simpa using e

variable [Nonempty ι]

/-- Conditional exact law from price responses near the target, with
    both sizes and their probabilities accounted for. -/
theorem balanced_of_prices {l h : α → Finset ι} {θ : ℚ} {k : ℕ}
    {P : Finset ι → Prop} {m : ι → ℚ} {b τ : ℚ} {n : ℕ}
    (pl : ∀ a, P (l a)) (ph : ∀ a, P (h a))
    (hl : ∀ a, (l a).card = k) (hh : ∀ a, (h a).card = k+1)
    (lo : 0 ≤ θ) (hi : θ ≤ 1)
    (total : ∑ i, m i = (k:ℚ)+θ)
    (hb : 0 < b) (hτ : 0 < τ) (hsize : (Fintype.card ι : ℚ)*b = 1)
    (pp : ∀ j, price (row l h θ) (fun i => corner m τ b i j))
    (box : ∀ j a i, |corner m τ b i j - row l h θ a i| ≤ 1)
    (hn : (0:ℚ) < n) (hlg : (Fintype.card ι : ℚ) ≤ n*(b/4*τ)^2) :
    SetLaw P m k θ := by
  have ht : ∀ a, (∑ i, row l h θ a i) = ∑ i, m i :=
    fun a => (row_total θ hl hh a).trans total.symm
  obtain ⟨z,hz,zs,he⟩ := law_of_prices ht hb hτ hsize pp box hn hlg
  exact row_law pl ph hl hh lo hi hz zs he

end Balance
