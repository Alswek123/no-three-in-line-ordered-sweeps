import OctagonBoard

/-! Scale every large board, retaining the integer rounding in both directions. -/
open Filter Topology
namespace CheckSquare
noncomputable section

def scaled (y : ℝ) (m : ℕ) := ⌊(m:ℝ)*y⌋₊

theorem unbounded {y : ℝ} (hy : 0 < y) : Tendsto (scaled y) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hy)

theorem scaled_le {y : ℝ} (hy : 0 < y) (m : ℕ) :
    (scaled y m:ℝ) ≤ (m:ℝ)*y := Nat.floor_le (by positivity)

theorem scaled_rate {y : ℝ} (hy : 0 < y) :
    Tendsto (fun m : ℕ => (scaled y m:ℝ)/m) atTop (𝓝 y) := by
  have z := (tendsto_nat_floor_div_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hy)).mul_const y
  rw [one_mul] at z
  refine z.congr' (Eventually.of_forall ?_)
  intro m
  change (scaled y m:ℝ)/((m:ℝ)*y)*y = _
  rw [← div_div,div_mul_cancel₀ _ hy.ne']

theorem sample {f : ℕ → ℕ} {z y : ℝ} (h : reaches f z) (hy : 0 < y) :
    Tendsto (fun m : ℕ => (f (scaled y m):ℝ)/m) atTop (𝓝 (z*y)) := by
  have z' := (h.comp (unbounded hy)).mul (scaled_rate hy)
  refine z'.congr' ?_
  filter_upwards [(unbounded hy).eventually (eventually_ge_atTop 1)] with m hm
  have hp : (scaled y m:ℝ) ≠ 0 := by positivity
  change (f (scaled y m):ℝ)/(scaled y m:ℝ)*((scaled y m:ℝ)/m) = _
  rw [← mul_div_assoc,div_mul_cancel₀ _ hp]

theorem choose_scale {a b z : ℝ} (hb : 0 < b) (hz : 0 < z) (ha : a < z*b) :
    ∃ y : ℝ, 0 < y ∧ y < b ∧ a < z*y := by
  obtain ⟨y,h,g⟩ := exists_between (show max 0 (a/z) < b from
    max_lt hb ((div_lt_iff₀ hz).mpr (by linarith)))
  exact ⟨y,(le_max_left _ _).trans_lt h,g,by
    have l := (div_lt_iff₀ hz).mp ((le_max_right _ _).trans_lt h)
    linarith⟩

theorem room {y b : ℝ} (h : y < b) (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, (m:ℝ)*y+c ≤ (m:ℝ)*b := by
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const
    (sub_pos.mpr h)).eventually (eventually_ge_atTop c)] with m hm
  linarith

theorem majorant {f : ℕ → ℕ} (h : ∀ m, f m ≤ 2*m) (b : ℝ) (hb : 2 < b) :
    ∀ᶠ m : ℕ in atTop, (f m:ℝ)/m < b := by
  filter_upwards [eventually_ge_atTop 1] with m hm
  apply lt_of_le_of_lt _ hb
  rw [div_le_iff₀ (by positivity : 0 < (m:ℝ))]
  exact_mod_cast h m
end
end CheckSquare
