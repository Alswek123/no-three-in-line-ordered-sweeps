import ArcBernstein
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

noncomputable section

def weight (d : ℕ) : ℝ := ↑d.totient / (d:ℝ)^2
def tot (n : ℕ) : ℝ := ∑ d ∈ Icc 1 n, weight d
def recip (k : ℕ) : ℝ := 1/(k:ℝ)^2
def Zeta (t : ℕ) := ∑ k ∈ Icc 1 t, recip k
def harmonic (N : ℕ) : ℝ := ∑ m ∈ Icc 1 N, 1/(m:ℝ)

def low : ℕ → ℕ
  | 0 => 0
  | k+1 => low k + 1000000 / (k+1)^2

theorem low_is_lower (k : ℕ) : (low k : ℝ) ≤ 1000000 * Zeta k := by
  induction k with
  | zero => simp [low,Zeta]
  | succ k ih =>
    rw [low,Nat.cast_add,Zeta,sum_Icc_succ_top (by omega),mul_add]
    apply add_le_add ih
    have h : ((1000000 / (k+1)^2 : ℕ) : ℝ) * ((k+1:ℕ):ℝ)^2 ≤ 1000000 := by
      exact_mod_cast Nat.div_mul_le_self 1000000 ((k+1)^2)
    rw [recip,←mul_div_assoc,mul_one]
    exact (le_div_iff₀ (by positivity)).mpr h

theorem zeta_floor : 100/61 ≤ Zeta 200 := by
  have aux : 100000000 ≤ low 200 * 61 := by decide +kernel
  have ha : (100000000:ℝ) ≤ (low 200:ℝ)*61 := by exact_mod_cast aux
  linarith only [ha,low_is_lower 200]

theorem H_bound {N : ℕ} (hn : 0 < N) : harmonic N ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn' : n = 0
    · subst n; simp [harmonic]
    have np : (0:ℝ) < n := by positivity
    have q := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div np.ne' (by positivity)] at q
    rw [harmonic,sum_Icc_succ_top (by omega),Nat.cast_succ]
    have eq : (n:ℝ)/(n+1) + 1/(n+1) = 1 := by field_simp
    have h := ih (by omega)
    unfold harmonic at h
    linarith

theorem tot_convolve (n t : ℕ) : tot n * Zeta t ≤ harmonic (n*t) := by
  let P := Icc 1 n ×ˢ Icc 1 t
  let W : ℕ × ℕ → ℝ := fun p => weight p.1 * recip p.2
  let m : ℕ × ℕ → ℕ := fun p => p.1*p.2
  have cover : ∀ p ∈ P, m p ∈ Icc 1 (n*t) := by
    rintro ⟨d,k⟩ hp
    obtain ⟨hd,hk⟩ := mem_product.mp hp
    obtain ⟨a,b⟩ := mem_Icc.mp hd
    obtain ⟨c,e⟩ := mem_Icc.mp hk
    exact mem_Icc.mpr ⟨Nat.mul_pos a c,Nat.mul_le_mul b e⟩
  rw [show tot n * Zeta t = ∑ p ∈ P, W p by
    unfold tot Zeta P W; rw [sum_mul_sum,sum_product]]
  rw [←sum_fiberwise_of_maps_to cover]
  apply sum_le_sum
  intro j hj
  have jp : 0 < j := (mem_Icc.mp hj).1
  let S := P.filter (fun p => m p = j)
  let V : ℕ → ℝ := fun d => (d.totient : ℝ) / (j:ℝ)^2
  have subset : S.image Prod.fst ⊆ j.divisors := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,jp.ne'⟩
  have inj : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q := by
    rintro ⟨d,k⟩ a ⟨e,l⟩ b he
    change d = e at he
    subst e
    obtain ⟨u,w⟩ := mem_filter.mp a
    have hpos : 0 < d := (mem_Icc.mp (mem_product.mp u).1).1
    have hkl : d*k = d*l := w.trans (mem_filter.mp b).2.symm
    rw [Nat.eq_of_mul_eq_mul_left hpos hkl]
  calc
    ∑ p ∈ S, W p = ∑ d ∈ S.image Prod.fst, V d := by
      rw [sum_image inj]
      apply sum_congr rfl
      intro p hp
      dsimp [W,V,weight,recip]
      rw [←(mem_filter.mp hp).2]
      simp only [m,Nat.cast_mul,mul_pow,div_mul_div_comm,mul_one]
    _ ≤ ∑ d ∈ j.divisors, V d := sum_le_sum_of_subset_of_nonneg subset
      (by intros; dsimp [V]; positivity)
    _ = 1 / (j:ℝ) := by
      unfold V
      simp only [div_eq_mul_inv,←sum_mul,←Nat.cast_sum,Nat.sum_totient]
      field_simp
      ring

theorem tot_bound {n : ℕ} (hn : 0 < n) :
    tot n ≤ 61/100 * (Real.log n + (1+Real.log 200)) := by
  have t : 0 ≤ tot n := sum_nonneg (fun i _ => by unfold weight; positivity)
  have h := (mul_le_mul_of_nonneg_left zeta_floor t).trans
    ((tot_convolve n 200).trans (H_bound (by positivity)))
  rw [Nat.cast_mul, Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity)] at h
  linarith

end
end ArcColour
