import ContactStability

open Filter Topology
namespace ContactBoard
noncomputable section
open Board Prellberg CheckSquare

variable {n : ℕ} {e : ℤ} {u : Profile} {r : Root} {s : ℕ → ℝ}

theorem forward (hu : u.Exact r) (he : e=0 ∨ e=1)
    (hs : ∀ n : ℕ, 0 ≤ s n) (ht : Tendsto s atTop (𝓝 0))
    (h : reaches (fun n => Dmono n e) (alpha r)) :
    reaches (fun n => restricted u n e (s n)) (alpha r) := by
  unfold reaches at h ⊢
  apply tendsto_order.mpr
  constructor
  · intro a ha
    let δ := (alpha r-a)/2
    have d : 0 < δ := by unfold δ;linarith only [ha]
    have v := tendsto_one_div_atTop_nhds_zero_nat
    have f := (h.sub (ht.const_mul 96)).sub (v.const_mul 48)
    have g := (((tendsto_const_nhds (x:=alpha r)).sub h).add
      (v.const_mul 2)).const_mul 384000
    have t : a+δ < alpha r - 96*0 - 48*0 := by unfold δ;linarith only [ha]
    have t' : 384000*(alpha r-alpha r+2*0) < δ^2 := by
      simpa using (pow_pos d 2)
    filter_upwards [f.eventually_const_lt t, g.eventually_lt_const t',eventually_ge_atTop 1]
      with n l c hn
    have hn' : 0 < (n:ℝ) := by positivity
    change a+δ < (Dmono n e:ℝ)/n-96*s n-48*(1/(n:ℝ)) at l
    change 384000*(alpha r-(Dmono n e:ℝ)/n+2*(1/(n:ℝ))) < δ^2 at c
    have price : 17/(10*(n:ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [show (1:ℝ) ≤ n by exact_mod_cast hn]
    have p : 384000*n*((n:ℝ)*alpha r+17/(10*n)-Dmono n e) < (δ*n)^2 := by
      field_simp at c
      rw [div_lt_iff₀ hn'] at c
      linarith only [mul_lt_mul_of_pos_right c hn',mul_le_mul_of_nonneg_left price hn'.le]
    have eq := (stability hu hn he (hs n)).trans_lt p
    change a < (restricted u n e (s n):ℝ)/n
    rw [lt_div_iff₀ hn']
    refine lt_of_not_ge ?_
    intro H
    field_simp at l
    rw [lt_div_iff₀ hn'] at l
    have m : δ*n ≤ max 0 ((Dmono n e:ℝ)-restricted u n e (s n)-96*n*s n-48) :=
      le_trans (by linarith only [H,l]) (le_max_right _ _)
    exact (not_le.mpr eq) (pow_le_pow_left₀ (by positivity) m 2)
  intro b hb
  filter_upwards [h.eventually_lt_const hb] with n hn
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Nat.cast_le.mpr (upper _ _ _ _))
    (Nat.cast_nonneg n)) hn

theorem reverse (r : Root) (he : e=0 ∨ e=1)
    (h : reaches (fun n => restricted u n e (s n)) (alpha r)) : conjectureTwo := by
  refine ⟨alpha r,root_order r,?_⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [h.eventually_const_lt ha] with n hn
    have p : Dmono n e ≤ D n := by
      rcases he with h|h
      · rw [h];exact le_max_left _ _
      rw [h];exact le_max_right _ _
    exact hn.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr
        ((upper _ _ _ _).trans p)) (Nat.cast_nonneg n))
  intro b hb
  have c (j : ℤ) := sequence_limit r id tendsto_id (fun _ => j)
  have q := (c 0 (fun _ => .inl rfl)).max (c 1 (fun _ => .inr rfl))
  rw [max_self] at q
  filter_upwards [q.eventually_lt_const hb] with n hn
  change (D n:ℝ)/n < b
  rw [D,Nat.cast_max,← max_div_div_right (Nat.cast_nonneg n)]
  exact lt_of_le_of_lt (max_le_max
    (div_le_div_of_nonneg_right (integer_bound n 0 (.inl rfl)) (Nat.cast_nonneg n))
    (div_le_div_of_nonneg_right (integer_bound n 1 (.inr rfl)) (Nat.cast_nonneg n))) hn

theorem equivalence (hu : u.Exact r) (he : e=0 ∨ e=1)
    (hs : ∀ n : ℕ, 0 ≤ s n) (ht : Tendsto s atTop (𝓝 0)) :
    conjectureTwo ↔ reaches (fun n => restricted u n e (s n)) (alpha r) := by
  refine ⟨fun h => forward hu he hs ht ?_,reverse r he⟩
  exact (CheckSquare.equivalence _ (root_order r)).2.1.mp h e he

#print axioms ContactBoard.equivalence
end
end ContactBoard
