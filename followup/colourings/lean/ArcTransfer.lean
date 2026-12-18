import ArcReflection
import ArcConsequence

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open scoped Classical
noncomputable section
variable {n : ℕ}

def StrictScan (r : Site n → Site n → Prop) : Prop :=
  (∀ x, ¬r x x) ∧ (∀ i j k, r i j → r j k → r i k) ∧
    (∀ i j, i ≠ j → r i j ∨ r j i)

theorem before_strict : StrictScan (@Before n) := by
  refine ⟨fun x => ?_,fun i j k => ?_,fun i j h => ?_⟩
  · simp [Before]
  · unfold Before; omega
  · by_contra! bad
    unfold Before at bad
    exact h (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

theorem back_strict : StrictScan (fun i j : Site n => Before (turn i) (turn j)) := by
  obtain ⟨a,b,c⟩ := @before_strict n
  refine ⟨fun i => a _,fun i j k => b _ _ _,fun i j h => c _ _ ?_⟩
  intro he
  apply h
  simpa only [twice] using congrArg turn he

def orderedRisk (r : Site n → Site n → Prop) (m : Site n → ℝ) (v : Site n) : ℝ :=
  ∑ p ∈ (univ : Finset (Site n × Site n)).filter
    (fun p => r p.1 p.2 ∧ r p.2 v ∧ area p.1 p.2 v = 0), m p.1 * m p.2

def Profile (r : Site n → Site n → Prop) (m : Site n → ℝ) (e : ℝ) : Prop :=
  StrictScan r ∧ (∀ i, 0 < m i ∧ m i ≤ 2/(n:ℝ)) ∧
    (∀ s, OnLine s → ∑ i ∈ s, m i ≤ 2-e) ∧
    (∀ v, orderedRisk r m v ≤ (1-e)*Real.log n)

def Duo (n : ℕ) (e c : ℝ) : Prop :=
  ∃ (r t : Site n → Site n → Prop) (m w : Site n → ℝ),
    Profile r m e ∧ Profile t w e ∧ ∀ v, c/n ≤ (m v+w v)/2

lemma cubic_profile (pn : 0 < n) (big : 500000 ≤ Real.log n)
    (r : Site n → Site n → Prop) (T : Site n → Site n)
    (ord : StrictScan r) (eq : ∀ v, orderedRisk r (mass ∘ T) v = risk (T v)) :
    Profile r (mass ∘ T) (1/2000) := by
  refine ⟨ord,?_,?_,?_⟩
  · intro i
    obtain ⟨p,q⟩ := mass_range (T i)
    refine ⟨p,q.trans ?_⟩
    rw [show 199/(100*(n:ℝ)) = (199/100)/n by ring]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · intro s hs
    exact (line_bound hs pn T).trans (by norm_num)
  · intro v
    rw [eq]
    linarith only [risk_cap (T v),big, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 200)]

theorem cubic_duo (pn : 0 < n) (big : 500000 ≤ Real.log n) :
    Duo n (1/2000) (2001/1400) := by
  refine ⟨Before,fun i j => Before (turn i) (turn j),mass,mass ∘ turn,
    cubic_profile pn big Before id before_strict (fun _ => rfl),
    cubic_profile pn big _ turn back_strict risk_reverse,?_⟩
  intro v
  rw [Function.comp_apply,average]
  exact le_of_eq (by ring)

/-- The remaining asymptotic selection and concentration theorem, stated as a hypothesis. -/
def PaletteTransfer : Prop := ∀ (e c t : ℝ), 0 < e → 0 < c → 1 < t*c →
  ∃ N : ℕ, ∀ n ≥ N, Duo n e c → ∀ k : ℕ, t*n ≤ k → Preparation n k

theorem preparation_of_transfer (h : PaletteTransfer) {t : ℝ} (ht : 1400/2001 < t) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, t*n ≤ k → Preparation n k := by
  obtain ⟨N,p⟩ := h (1/2000) (2001/1400) t (by norm_num) (by norm_num) (by linarith)
  obtain ⟨M,hm⟩ := exists_nat_gt (Real.exp 500000)
  refine ⟨N+M+1,fun n hn => p n (by omega) (cubic_duo (by omega) ?_)⟩
  have np : 0 < n := by omega
  have ht' : (M:ℝ) ≤ n := by exact_mod_cast (show M ≤ n by omega)
  exact (Real.le_log_iff_exp_le (by positivity)).mpr (hm.le.trans ht')

theorem gap_of_transfer (h : PaletteTransfer) :
    ∃ N : ℕ, ∀ n ≥ N, 3*n ≤ 10 * (n - arcNumber n) := by
  obtain ⟨N,p⟩ := preparation_of_transfer h (by norm_num : (1400:ℝ)/2001 < 6999/10000)
  apply gap_of_preparation
  refine ⟨N+10000,fun n hn => p n (by omega) (7*n/10) ?_⟩
  have h1 : (10000:ℝ) ≤ n := by exact_mod_cast (show 10000 ≤ n by omega)
  have h2 : 7*(n:ℝ) ≤ ((7*n/10:ℕ):ℝ)*10+10 := by
    exact_mod_cast (show 7*n ≤ 7*n/10*10+10 by omega)
  linarith

end
end ArcColour
