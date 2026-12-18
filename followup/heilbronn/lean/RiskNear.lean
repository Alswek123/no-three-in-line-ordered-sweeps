import GeoLine
import MomBase
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Heil.Risk
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
variable {n R B : ℕ} {v : Site n} {m C : ℝ}

def neighbors (v : Site n) (D : ℕ) :=
  univ.filter fun r => r ≠ v ∧ dist r v ≤ D

lemma neighbors_card (v : Site n) (D : ℕ) : (neighbors v D).card ≤ (2*D+1)^2 := by
  have h : (neighbors v D).card ≤ (offsets D ×ˢ offsets D).card := by
    apply card_le_card_of_injOn (fun r =>
      ((v.1.val:ℤ)-r.1.val, (v.2.val:ℤ)-r.2.val))
    · intro r hr
      have z := (mem_filter.mp hr).2.2
      unfold dist at z
      exact mem_product.mpr ⟨offsets_mem ((natAbs_gap _ _).trans_le ((le_max_left _ _).trans z)),
        offsets_mem ((natAbs_gap _ _).trans_le ((le_max_right _ _).trans z))⟩
    · intro i _ j _ he
      obtain ⟨x,y⟩ := Prod.mk.inj he
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [card_product] at h
  rw [sq]
  exact h.trans (Nat.mul_le_mul (offsets_card _) (offsets_card _))

def nearRoom (B : ℕ) (C : ℝ) (n : ℕ) : Prop :=
  20000*(2*(B:ℝ)+1)^2*C ≤ (n:ℝ)^(1/2:ℝ)

theorem eventually_nearRoom (B : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, nearRoom B C n := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)^(1/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  exact t.eventually (eventually_ge_atTop _)

lemma near_budget (hs : nearRoom B C n) (hC : 0 ≤ C)
    (hm : m = 1001/(1000*(n:ℝ))) (hr : (R:ℝ) ≤ (n:ℝ)^(1/4:ℝ))
    (v : Site n) : (neighbors v (B*R)).card * (m*C) ≤ 1/10000 := by
  have hn := Nat.zero_lt_of_lt v.1.isLt
  have hp : (0:ℝ) < n := by positivity
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  have ht : m ≤ 2/(n:ℝ) := by
    rw [hm,div_le_div_iff₀ (by positivity) hp]
    linarith
  have hs1 : ((neighbors v (B*R)).card:ℝ) ≤ (2*((B:ℝ)*R)+1)^2 := by
    exact_mod_cast neighbors_card v (B*R)
  have hs2 : 2*((B:ℝ)*R)+1 ≤ (2*(B:ℝ)+1)*((n:ℝ)^(1/4:ℝ)) := by
    have h := Real.one_le_rpow (show (1:ℝ) ≤ n by exact_mod_cast hn)
      (by norm_num : (0:ℝ) ≤ 1/4)
    linarith only [h,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) B)]
  have c := hs1.trans (pow_le_pow_left₀ (by positivity) hs2 2)
  apply (mul_le_mul c (mul_le_mul_of_nonneg_right ht hC) (mul_nonneg hm0 hC)
    (by positivity)).trans
  rw [mul_pow,←Real.rpow_mul_natCast hp.le,show (1/4:ℝ)*(↑(2:ℕ):ℝ) = 1/2 by norm_num]
  have e : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(1/2:ℝ) = n := by
    rw [← Real.rpow_add hp,show (1/2:ℝ)+1/2 = 1 by norm_num,Real.rpow_one]
  unfold nearRoom at hs
  have x := mul_le_mul_of_nonneg_right hs (show 0 ≤ (n:ℝ)^(1/2:ℝ) by positivity)
  rw [e] at x
  rw [div_mul_eq_mul_div,←mul_div_assoc,div_le_iff₀ hp]
  linarith only [x]

theorem near_loss {Ω : Type*} {E : (Ω → ℝ) → ℝ} {Z W : Ω → ℝ} {X : Site n → Ω → ℝ}
    (hs : nearRoom B C n) (hC : 0 ≤ C) (hm : m = 1001/(1000*(n:ℝ)))
    (hr : (R:ℝ) ≤ (n:ℝ)^(1/4:ℝ)) (P : Mom.Positive E)
    (hZ : ∀ ω, 0 ≤ Z ω) (hX : ∀ r ω, 0 ≤ X r ω)
    (joint : ∀ r, r ≠ v → E (fun ω => Z ω * X r ω) ≤ m*C)
    (cover : ∀ ω, 0 < W ω → ∃ r, r ≠ v ∧ dist r v ≤ B*R ∧ W ω ≤ Z ω * X r ω) :
    E W ≤ 1/10000 := by
  apply le_trans _ (near_budget hs hC hm hr v)
  rw [←nsmul_eq_mul,←sum_const]
  apply le_trans _ (sum_le_sum (s:=neighbors v (B*R)) (fun r hr => joint r (mem_filter.mp hr).2.1))
  rw [←P.sum _ (fun r ω => Z ω * X r ω)]
  apply P.mono
  intro ω
  have t (r : Site n) (_ : r ∈ neighbors v (B*R)) : 0 ≤ Z ω * X r ω :=
    mul_nonneg (hZ ω) (hX _ _)
  by_cases pos : 0 < W ω
  · obtain ⟨r,ne,h,g⟩ := cover ω pos
    exact g.trans (single_le_sum t (mem_filter.mpr ⟨mem_univ _,ne,h⟩))
  · exact (le_of_not_gt pos).trans (sum_nonneg t)
end
end Heil.Risk
