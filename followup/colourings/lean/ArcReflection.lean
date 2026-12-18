import ArcFinite

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open scoped Classical
noncomputable section
variable {n : ℕ}

def turn (v : Site n) : Site n := (⟨n-1-v.1.val,by omega⟩,v.2)

theorem twice (v : Site n) : turn (turn v) = v := by
  refine Prod.ext ?_ rfl
  apply Fin.ext
  dsimp [turn]
  omega

lemma point_turn (v : Site n) : point (turn v) = 1 - point v := by
  have np : 0 < n := Nat.zero_lt_of_lt v.1.isLt
  have e : (((turn v).1.val:ℕ):ℝ) + 1 + v.1.val = n := by
    have q : (turn v).1.val + 1 + v.1.val = n := by dsimp [turn]; omega
    exact_mod_cast q
  unfold point
  field_simp
  linarith

theorem average (v : Site n) :
    (mass v + mass (turn v))/2 = 2001/(1400*n) := by
  unfold mass
  rw [point_turn,←add_div]
  have e := reflect (point v)
  rw [show hand (point v)+hand (1-point v) = 2*(2001/1400) by linarith]
  ring

lemma turn_eq (i : Site n) : ((turn i).1.val:ℤ) = n-1-(i.1.val:ℤ) := by
  dsimp [turn]
  omega

lemma turn_area (i j v : Site n) : area (turn i) (turn j) (turn v) = -area i j v := by
  unfold area
  rw [turn_eq,turn_eq,turn_eq]
  dsimp [turn]
  ring

def pastBack (v : Site n) : Finset (Site n × Site n) :=
  univ.filter fun p => Before (turn p.1) (turn p.2) ∧ Before (turn p.2) (turn v) ∧
    area p.1 p.2 v = 0

def riskBack (v : Site n) :=
  ∑ p ∈ pastBack v, mass (turn p.1) * mass (turn p.2)

lemma turn_pair (v i j : Site n) :
    (i,j) ∈ pastBack v ↔ (turn i,turn j) ∈ past (turn v) := by
  simp [pastBack,past_iff,turn_area]

theorem risk_reverse (v : Site n) : riskBack v = risk (turn v) := by
  unfold riskBack risk
  apply sum_bij (fun p _ => (turn p.1,turn p.2))
  · rintro ⟨i,j⟩ hp
    exact (turn_pair v i j).mp hp
  · rintro ⟨i,j⟩ _ ⟨k,l⟩ _ eq
    have h := congrArg (fun p : Site n × Site n => (turn p.1,turn p.2)) eq
    simpa only [twice] using h
  · rintro ⟨i,j⟩ h
    refine ⟨(turn i,turn j),(turn_pair v _ _).mpr ?_,?_⟩
    · simpa only [twice] using h
    · simp only [twice]
  · intros; rfl

def OnLine (s : Finset (Site n)) : Prop :=
  ∃ a b c : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧
    ∀ v ∈ s, a*v.1.val + b*v.2.val = c

theorem line_count {s : Finset (Site n)} (h : OnLine s) : s.card ≤ n := by
  obtain ⟨a,b,c,ab,e⟩ := h
  apply le_trans (b:=(univ : Finset (Fin n)).card) _ (by simp)
  cases ab with
  | inl ha =>
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro x hx y hy he
    have t := e x hx
    rw [he] at t
    refine Prod.ext ?_ he
    apply Fin.ext
    have w := mul_left_cancel₀ ha (add_right_cancel (t.trans (e y hy).symm))
    exact_mod_cast w
  | inr hb =>
    apply card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _)
    intro x hx y hy he
    have t := e x hx
    rw [he] at t
    refine Prod.ext he ?_
    apply Fin.ext
    have w := mul_left_cancel₀ hb (add_left_cancel (t.trans (e y hy).symm))
    exact_mod_cast w

theorem line_bound {s : Finset (Site n)} (h : OnLine s) (pn : 0 < n)
    (T : Site n → Site n) : ∑ i ∈ s, mass (T i) ≤ 199/100 := by
  apply (sum_le_sum (s:=s) fun i _ => (mass_range (T i)).2).trans
  rw [sum_const,nsmul_eq_mul]
  have le : (s.card:ℝ) ≤ n := by exact_mod_cast line_count h
  apply (mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ 199/(100*(n:ℝ)))).trans
  apply le_of_eq
  field_simp
  ring

end
end ArcColour
