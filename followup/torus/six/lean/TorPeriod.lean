import TorTable
import Mathlib.Tactic.IntervalCases

/-! Periods are stated directly in terms of the maximum with primitive lines. -/
namespace TorusSix

def Period (d : ℤ) : Prop :=
  0 < d ∧ ∀ n : ℤ, 0 < n → ∀ v, Maximum 6 n v ↔ Maximum 6 (n+d) v

lemma shift {n d : ℤ} (h : 108 ∣ d) : value (n+d) = value n := by
  have aux (t : ℤ) (ht : t ∣ 108) : t ∣ n+d ↔ t ∣ n := by
    have hd := dvd_trans ht h
    exact ⟨fun he => by simpa using dvd_sub he hd,fun he => dvd_add he hd⟩
  unfold value
  simp only [aux 3 (by decide),aux 2 (by decide),aux 9 (by decide),aux 4 (by decide),
    aux 27 (by decide)]

lemma ten_multiple {n : ℤ} (h : value n = 10) : 18 ∣ n := by
  unfold value at h
  split_ifs at h with h3 h2 h9 h4 <;> try contradiction
  exact (cop2 (m:=9) (by decide)).mul_dvd h2 h9

lemma two_checks {d : ℤ} (h : value (18+d) = 10) (k : value (90+d) = 10) :
    108 ∣ d := by
  have he : 18 ∣ d := by simpa using dvd_sub (ten_multiple h) (dvd_refl (18:ℤ))
  obtain ⟨x,rfl⟩ := he
  have aux (n : ℤ) : value (n+18*x) = value (n+18*(x%6)) := by
    rw [show n+18*x = n+18*(x%6)+108*(x/6) by omega]
    exact shift (dvd_mul_right _ _)
  rw [aux] at h k
  have hz : x%6 = 0 := by
    have xa : 0 ≤ x%6 := by omega
    have xb : x%6 < 6 := by omega
    generalize x%6 = z at h k xa xb ⊢
    interval_cases z <;> first | rfl | exact absurd h (by decide) | exact absurd k (by decide)
  exact ⟨x/6,by omega⟩

theorem all_periods {d : ℤ} : Period d ↔ 0 < d ∧ 108 ∣ d := by
  constructor
  · rintro ⟨hd,h⟩
    have hv (n : ℤ) (hn : 0 < n) : value (n+d) = value n :=
      maximum_unique (table (by omega)) ((h n hn _).mp (table hn))
    exact ⟨hd,two_checks ((hv 18 (by decide)).trans (by decide))
      ((hv 90 (by decide)).trans (by decide))⟩
  · rintro ⟨hd,h⟩
    refine ⟨hd,?_⟩
    intro n hn v
    have hl := table hn
    have hr := table (n:=n+d) (by omega)
    rw [shift h] at hr
    exact ⟨fun hv => (maximum_unique hl hv) ▸ hr,fun hv => (maximum_unique hr hv) ▸ hl⟩

theorem least_period : Period 108 ∧ ∀ d, Period d → 108 ≤ d := by
  refine ⟨all_periods.mpr ⟨by decide,dvd_refl _⟩,?_⟩
  intro d h
  exact Int.le_of_dvd (all_periods.mp h).1 (all_periods.mp h).2

end TorusSix
