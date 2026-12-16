import TorTen
import TorConjecture
/-! Full maximum in width six. The upper bounds require no finite search. -/
namespace TorusSix

def value (n : ℤ) : ℕ :=
  if 3 ∣ n then
    if 2 ∣ n then
      if 9 ∣ n then
        if 4 ∣ n ∨ 27 ∣ n then 12 else 10
      else 8
    else if 9 ∣ n then 6 else 4
  else if 2 ∣ n then 4 else 2

theorem table {n : ℤ} (hn : 0 < n) : Maximum 6 n (value n) := by
  apply exact_iff.mp
  unfold value
  by_cases h3 : 3 ∣ n
  · rw [if_pos h3]
    by_cases h2 : 2 ∣ n
    · rw [if_pos h2]
      by_cases h9 : 9 ∣ n
      · rw [if_pos h9]
        have h18 : 18 ∣ n := (cop2 (m:=9) (by decide)).mul_dvd h2 h9
        by_cases hb : 4 ∣ n ∨ 27 ∣ n
        · rw [if_pos hb]
          refine ⟨fun _ _ h => upper_twelve h,?_⟩
          rcases hb with h|h
          · have hc := cop2 (m:=9) (by decide)
            exact has36.lift hn ((hc.mul_left hc).mul_dvd h h9)
          · exact has54.lift hn ((cop2 (m:=27) (by decide)).mul_dvd h2 h)
        · rw [if_neg hb]
          refine ⟨?_,has18.lift hn h18⟩
          obtain ⟨m,rfl⟩ := h18
          have hm2 : ¬ 2 ∣ m := by
            rintro ⟨u,rfl⟩
            exact hb (Or.inl ⟨9*u,by ring⟩)
          have hm3 : ¬ 3 ∣ m := by
            rintro ⟨u,rfl⟩
            exact hb (Or.inr ⟨2*u,by ring⟩)
          exact fun _ _ h => upper_ten h hm2 hm3
      · rw [if_neg h9]
        refine ⟨?_,has6.lift hn ((cop2 (m:=3) (by decide)).mul_dvd h2 h3)⟩
        obtain ⟨m,rfl⟩ := h3
        have hm : ¬ 3 ∣ m := fun he => h9 (mul_dvd_mul_left 3 he)
        exact fun _ _ h => upper_eight h hm
    · rw [if_neg h2]
      by_cases h9 : 9 ∣ n
      · rw [if_pos h9]
        exact ⟨fun _ _ h => upper_odd h h2,has9.lift hn h9⟩
      · rw [if_neg h9]
        refine ⟨?_,has3.lift hn h3⟩
        obtain ⟨m,rfl⟩ := h3
        have hm2 : ¬ 2 ∣ m := fun he => h2 (dvd_mul_of_dvd_right he 3)
        have hm3 : ¬ 3 ∣ m := fun he => h9 (mul_dvd_mul_left 3 he)
        exact fun _ _ h => upper_odd_three h hm2 hm3
  · rw [if_neg h3]
    by_cases h2 : 2 ∣ n
    · rw [if_pos h2]
      exact ⟨fun _ _ h => upper_third h h3,has2.lift hn h2⟩
    · rw [if_neg h2]
      exact ⟨fun _ _ h => upper_two h h2 h3,has1.lift hn (one_dvd _)⟩

lemma maximum_unique {m n : ℤ} {u v : ℕ} (hu : Maximum m n u) (hv : Maximum m n v) :
    u = v := by
  obtain ⟨S,hs,hc,e⟩ := hu.2
  obtain ⟨T,ht,hd,f⟩ := hv.2
  have := hu.1 T ht hd
  have := hv.1 S hs hc
  omega

end TorusSix
