import SaturatedProblem
import RevealMain
import TwoInEach

open Finset
noncomputable section
namespace Reveal

variable {V : Type} [Fintype V] [DecidableEq V]

variable {I : Type} {L : Atlas V I} {w : I → ℝ} {S t W : ℝ} {n : ℕ} {F : Family V}

theorem full_drop (s : Scale V n S t W) (hw : L.Weights w S t W) (hl : L.legal F)
    (hm : F.m = 2*n) : F.avgH n ≤ 2*Real.log n - Real.log n/4000 := by
  have hn := s.side
  let k := n-1
  have ek : n = k+1 := by unfold k; omega
  have hkm : k+1 < F.m := by omega
  by_contra! hx
  have a := drop_sum s hw hl k hkm (by omega)
    (by rw [← ek]; linarith only [hx,s.large])
  have h0 := s.first F (show 0 < F.m by omega)
  have h1 := s.first F (show 1 < F.m by omega)
  have h2 := F.decreases (show k ≤ n by omega) (show n < F.m by omega)
  have h3 : 99*(n:ℝ) ≤ 100*k := by exact_mod_cast (show 99*n ≤ 100*k by omega)
  have h4 : 99*(n:ℝ)^2 ≤ 100 * (k:ℝ) * (k+1) := by
    have e : (n:ℝ) = k+1 := by exact_mod_cast ek
    rw [e] at h3 ⊢
    nlinarith
  rw [← ek] at a
  linarith only [a,h0,h1,h2,hx,s.density,s.large,mul_le_mul_of_nonneg_right h4 hw.pos.le]

theorem full_log (s : Scale V n S t W) (hw : L.Weights w S t W) (hl : L.legal F)
    (hm : F.m = 2*n) : Real.log (F.sets.card:ℝ) ≤ (2-1/10000)*(n:ℝ)*Real.log n := by
  have hn := s.side
  have a := full_drop s hw hl hm
  have hfirst : ∑ i ∈ range n, F.avgH i ≤ (n:ℝ)*(2*Real.log n) := by
    simpa using (sum_le_sum (s := range n) fun i hi =>
      s.first F (show i < F.m by have := mem_range.mp hi; omega))
  have hlast : ∑ i ∈ range n, F.avgH (n+i) ≤
      (n:ℝ)*(2*Real.log n-Real.log n/4000) := by
    have he (i : ℕ) (hi : i ∈ range n) : F.avgH (n+i) ≤
        2*Real.log n-Real.log n/4000 :=
      (F.decreases (Nat.le_add_right n i)
        (by have := mem_range.mp hi; omega)).trans a
    simpa only [sum_const,card_range,nsmul_eq_mul] using sum_le_sum he
  have hsum := F.all_entropy
  have hf := logs F.m
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [hm,two_mul,sum_range_add] at hsum
  rw [hm] at hf
  push_cast at hf
  rw [Real.log_mul (by norm_num) hn'.ne'] at hf
  rw [← two_mul] at hsum
  linarith only [hn',hfirst,hlast,hsum,hf,mul_le_mul_of_nonneg_left log_two hn'.le,
    mul_le_mul_of_nonneg_left s.large hn'.le]

theorem saturated_log (hn : 0 < n) {A : Finset (Finset (Site n))} (ha : A.Nonempty)
    (h : ∀ T ∈ A, T.card = 2*n ∧ legalSet T) :
    Real.log (A.card:ℝ) ≤ ((2:ℝ)-1/10000)*n*Real.log n := by
  rcases le_total (Real.log n) 5500 with hs | hs
  · exact short_board hn hs ha h
  let F : Family (Site n) := ⟨A,2*n,ha,fun T ht => (h T ht).1⟩
  have hk : 0 < Grid.levels n := by
    have hh : 0 < (Grid.levels n:ℝ) := by linarith [(Grid.level_bounds hs).1]
    exact_mod_cast hh
  have hl := Grid.allowed (Grid.levels n) F (fun T ht => (h T ht).2)
  exact full_log (Grid.scale hs) (Grid.weights hn hk) hl rfl

theorem saturated_saving : saturatedStatement := by
  classical
  intro n hn
  rcases (saturated n).card.eq_zero_or_pos with h | h
  · rw [h,zero_pow (by decide : (10000:ℕ) ≠ 0)]
    exact Nat.zero_le _
  have hm : ∀ T ∈ saturated n, T.card = 2*n ∧ legalSet T := by
    intro T ht
    exact (mem_filter.mp ht).2
  have hx := saturated_log hn (card_pos.mp h) hm
  have hp : (0:ℝ) < (saturated n).card := by exact_mod_cast h
  have hy : ((saturated n).card:ℝ)^10000 ≤ (n:ℝ)^(19999*n) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hx]
  exact_mod_cast hy

end Reveal
