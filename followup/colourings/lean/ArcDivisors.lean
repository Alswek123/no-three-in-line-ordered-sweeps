import ArcTotient

namespace ArcColour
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
end ArcColour
