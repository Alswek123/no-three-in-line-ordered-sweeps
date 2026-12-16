import OctagonForward

/-! The two formulations are equivalent, even for either prescribed colour. -/

open Filter Topology
namespace CheckSquare
open Board Prellberg
noncomputable section

theorem backward (r : Root) (h : reaches (O (alpha r)) 2)
    (e : ℤ) (he : e=0 ∨ e=1) : reaches (fun n => Dmono n e) (alpha r) := by
  let z := alpha r
  have hz : 0 < z := alpha_pos r
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨y,hy,hy',hay⟩ := choose_scale (b:=z/2) (by positivity) (by norm_num : (0:ℝ) < 2)
      (show a < 2*(z/2) by linarith)
    filter_upwards [(sample h hy).eventually_const_lt hay,room hy' z] with n hn b
    let m := scaled y n
    let k := ⌊(2*m:ℝ)/z⌋₊
    have mk : (k:ℝ) ≤ (2*m:ℝ)/z := Nat.floor_le (by positivity)
    have kn : k+2 ≤ n := by
      have v := (le_div_iff₀ hz).mp mk
      have u : (m:ℝ) ≤ n*y := scaled_le hy n
      have p : ((k:ℝ)+2)*z ≤ n*z := by linarith only [v,u,b]
      exact_mod_cast le_of_mul_le_mul_right p hz
    exact hn.trans_le (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (reverse_rotated m k kn he)) (Nat.cast_nonneg n))
  intro b hb
  have c := sequence_limit r id tendsto_id (fun _ => e) (fun _ => he)
  filter_upwards [c.eventually_lt_const hb] with n hn
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (integer_bound n e he)
    (Nat.cast_nonneg n)) hn

theorem either_colour {z : ℝ} (g : ∀ e : ℤ, (e=0 ∨ e=1) →
    reaches (fun n => Dmono n e) z) : reaches D z := by
  have h := (g 0 (Or.inl rfl)).max (g 1 (Or.inr rfl))
  rw [max_self] at h
  refine h.congr' (Eventually.of_forall ?_)
  intro n
  change max ((Dmono n 0:ℝ)/n) ((Dmono n 1:ℝ)/n) = ((D n:ℝ)/n)
  unfold D
  rw [Nat.cast_max,max_div_div_right (Nat.cast_nonneg n)]

theorem root_unique {x y : ℝ} (a : middleRoot x) (b : middleRoot y) : x=y := by
  obtain ⟨hx,u,v,hux,hxv,ax⟩ := a
  obtain ⟨hy,c,d,hcy,hyd,ay⟩ := b
  have hu := (ay u).mp ((ax u).mpr (Or.inl rfl))
  have hv := (ay v).mp ((ax v).mpr (Or.inr (Or.inr rfl)))
  rcases (ay x).mp hx with h|h|h
  · rcases hu with h'|h'|h' <;> linarith
  · exact h
  · rcases hv with h'|h'|h' <;> linarith

/-- On the m by m square cut by |2(u+v+1-m)|, |2(u-v)| ≤ floor(2m/z),
    attaining all but o(m) of the 2m row slots is equivalent to Conjecture 2. -/
theorem equivalence (z : ℝ) (hz : middleRoot z) :
    (conjectureTwo ↔ reaches (O z) 2) ∧
    (conjectureTwo ↔ ∀ e : ℤ, (e=0 ∨ e=1) → reaches (fun n => Dmono n e) z) ∧
    (conjectureTwo → reaches F 2) := by
  obtain ⟨r⟩ := rootExists
  rw [root_unique hz (root_order r)]
  have h : conjectureTwo → reaches D (alpha r) := by
    rintro ⟨x,hx,g⟩
    rwa [root_unique hx (root_order r)] at g
  exact ⟨⟨fun c => forward r (h c),
    fun g => ⟨_,root_order r,either_colour (backward r g)⟩⟩,
    ⟨fun c => backward r (forward r (h c)),fun g => ⟨_,root_order r,either_colour g⟩⟩,
    fun c => ordinary r (h c)⟩

#print axioms CheckSquare.concentration
#print axioms CheckSquare.transfer
#print axioms CheckSquare.equivalence
end
end CheckSquare
