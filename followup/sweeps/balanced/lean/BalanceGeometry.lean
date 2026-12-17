import BalanceTrial

namespace Balance
open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000


/-- A divisor of both displaced coordinates divides one fixed determinant. -/
theorem divisor_line {x y a b t g : ℤ}
    (h : g ∣ x+t*a) (h' : g ∣ y+t*b) : g ∣ a*y-b*x := by
  rw [show a*y-b*x = a*(y+t*b) - b*(x+t*a) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right h' _) (dvd_mul_of_dvd_right h _)

/-- Two possible parameters come from a single congruence class, since
    the direction vector admits a Bézout identity. -/
theorem divisor_spacing {x y a b t u g p q : ℤ}
    (h : g ∣ x+t*a) (h' : g ∣ y+t*b) (k : g ∣ x+u*a) (k' : g ∣ y+u*b)
    (e : p*a+q*b = 1) : g ∣ t-u := by
  have eq : t-u = p*((x+t*a)-(x+u*a)) + q*((y+t*b)-(y+u*b)) := by
    have z := congrArg (fun r : ℤ => (t-u)*r) e
    change (t-u)*(p*a+q*b) = (t-u)*1 at z
    linarith
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_right (dvd_sub h k) _)
    (dvd_mul_of_dvd_right (dvd_sub h' k') _)

/-- A dyadic shell contributes at most 6/d for each possible gcd. -/
theorem shell {t g d n : ℚ} (ht : 0 < t) (hg : 0 < g) (hd : 0 < d)
    (hg' : g*d ≤ 2*t) (hn : n ≤ 1+4*t/(g*d)) :
    n*(g/t) ≤ 6/d := by
  have e : n*(g*d) ≤ 1*(g*d) + 4*t := by
    have z := mul_le_mul_of_nonneg_right hn (mul_pos hg hd).le
    rwa [add_mul,div_mul_cancel₀ _ (mul_pos hg hd).ne'] at z
  rw [← mul_div_assoc,div_le_div_iff₀ ht hd]
  linarith

variable {ι : Type}

def GroupAt [LT ι] (t : ι) (s : Finset ι) : Prop :=
  ∀ j ∈ s, j = t ∨ j < t

theorem new_trial [LinearOrder ι] {t u : ι} {s : Finset ι}
    (h : GroupAt t s) (lt : t < u) : u ∉ s := by
  intro hu
  rcases h _ hu with eq|r
  · exact (ne_of_gt lt) eq
  · exact (not_lt_of_ge lt.le) r

/-- One endpoint per conflicting pair suffices to insert a chosen point. -/
theorem remove_one [DecidableEq ι] (s : Finset ι) (pairs : Finset (ι × ι)) :
    ∃ r : Finset ι, r ⊆ s ∧ s.card ≤ r.card + pairs.card ∧
      ∀ p ∈ pairs, ¬(p.1 ∈ r ∧ p.2 ∈ r) := by
  let D := pairs.image Prod.fst
  refine ⟨s \ D, sdiff_subset, ?_, ?_⟩
  · have h : D.card ≤ pairs.card := card_image_le
    have z : s ⊆ s \ D ∪ D := by
      intro i hi
      by_cases h : i ∈ D
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
    exact (card_le_card z).trans ((card_union_le _ _).trans (Nat.add_le_add_left h _))
  · intro p hp r
    exact (mem_sdiff.mp r.1).2 (mem_image_of_mem Prod.fst hp)

end Balance
