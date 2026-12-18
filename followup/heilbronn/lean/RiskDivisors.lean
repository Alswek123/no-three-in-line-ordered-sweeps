/- Adapted from the local plane26 colourings proof, ArcTotient.lean and ArcDivisors.lean. -/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Heil.Risk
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
end Heil.Risk

namespace Heil.Risk
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

noncomputable section

lemma multiples_closed (h : ℕ → ℝ) (X : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ a ∈ Icc 1 X, if d ∣ a then h a else 0) =
      ∑ j ∈ Icc 1 (X/d), h (d*j) := by
  rw [←sum_filter]
  symm
  apply sum_bij (fun j _ => d*j)
  · intro j hj
    obtain ⟨jp,jm⟩ := mem_Icc.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd jp,by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp jm⟩,dvd_mul_right d j⟩
  · intro i _ j _ eq
    exact Nat.eq_of_mul_eq_mul_left hd eq
  · intro a ha
    obtain ⟨ha,j,rfl⟩ := mem_filter.mp ha
    obtain ⟨jp,jm⟩ := mem_Icc.mp ha
    refine ⟨j,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hd).mpr ?_⟩,rfl⟩
    · by_contra! he
      rw [show j = 0 by omega,mul_zero] at jp
      omega
    · rwa [mul_comm]
  · intros; rfl

lemma multiples_open (h : ℕ → ℝ) (j : ℕ) {d : ℕ} (hd : 0 < d) :
    (∑ b ∈ Ico 1 (d*j), if d ∣ b then h b else 0) =
      ∑ k ∈ Ico 1 j, h (d*k) := by
  rw [←sum_filter]
  symm
  apply sum_bij (fun k _ => d*k)
  · intro k hk
    obtain ⟨kp,km⟩ := mem_Ico.mp hk
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hd kp,
      Nat.mul_lt_mul_of_pos_left km hd⟩,dvd_mul_right d k⟩
  · intro i _ k _ eq
    exact Nat.eq_of_mul_eq_mul_left hd eq
  · intro b hb
    obtain ⟨hb,k,rfl⟩ := mem_filter.mp hb
    obtain ⟨kp,km⟩ := mem_Ico.mp hb
    refine ⟨k,mem_Ico.mpr ⟨?_,lt_of_mul_lt_mul_left' km⟩,rfl⟩
    by_contra! he
    rw [show k = 0 by omega,mul_zero] at kp
    omega
  · intros; rfl

def share (d a b : ℕ) : ℝ := if d ∣ a then (if d ∣ b then (d.totient:ℝ) else 0) else 0

lemma share_sum {n a : ℕ} (b : ℕ) (ha : 0 < a) (an' : a ≤ n) :
    (∑ d ∈ Icc 1 n, share d a b) = (Nat.gcd a b:ℝ) := by
  have gp := Nat.gcd_pos_of_pos_left b ha
  have eq : (Icc 1 n).filter (fun d => d ∣ a ∧ d ∣ b) = (Nat.gcd a b).divisors := by
    ext d
    rw [mem_filter,mem_Icc,Nat.mem_divisors,Nat.dvd_gcd_iff]
    constructor
    · exact fun h => ⟨h.2,gp.ne'⟩
    · exact fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1.1 ha,
        (Nat.le_of_dvd ha h.1.1).trans an'⟩,h.1⟩
  have h (d : ℕ) : share d a b =
      if d ∣ a ∧ d ∣ b then (d.totient:ℝ) else 0 := by
    by_cases p : d ∣ a <;> simp [share,p]
  simp_rw [h]
  rw [←sum_filter,eq,←Nat.cast_sum,Nat.sum_totient]

def triSum (X : ℕ) (F : ℕ → ℕ → ℝ) := ∑ a ∈ Icc 1 X, ∑ b ∈ Ico 1 a, F a b

lemma tri_div (F : ℕ → ℕ → ℝ) (X : ℕ) {d : ℕ} (hd : 0 < d) :
    triSum X (fun a b => F a b * share d a b) =
      triSum (X/d) (fun j k => F (d*j) (d*k) * (d.totient:ℝ)) := by
  let H := fun a => ∑ b ∈ Ico 1 a, if d ∣ b then F a b * (d.totient:ℝ) else 0
  have z (a : ℕ) : (∑ b ∈ Ico 1 a, F a b * share d a b) =
      if d ∣ a then H a else 0 := by
    by_cases h : d ∣ a <;> simp [h,share,H,mul_ite]
  unfold triSum
  simp_rw [z]
  rw [multiples_closed H X hd]
  exact sum_congr rfl fun j _ => multiples_open (fun b => F (d*j) b * (d.totient:ℝ)) j hd

theorem exchange (F : ℕ → ℕ → ℝ) {n X : ℕ} (xn : X ≤ n) :
    triSum X (fun a b => F a b * (Nat.gcd a b:ℝ)) =
      ∑ d ∈ Icc 1 n, triSum (X/d) (fun j k => F (d*j) (d*k) * (d.totient:ℝ)) := by
  trans ∑ d ∈ Icc 1 n, triSum X (fun a b => F a b * share d a b)
  · unfold triSum
    rw [sum_comm (s:=Icc 1 n)]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm (s:=Icc 1 n)]
    apply sum_congr rfl
    intro b _
    obtain ⟨p,q⟩ := mem_Icc.mp ha
    rw [←mul_sum,share_sum b p (q.trans xn)]
  · exact sum_congr rfl fun d hd => tri_div F X (mem_Icc.mp hd).1

end
end Heil.Risk
