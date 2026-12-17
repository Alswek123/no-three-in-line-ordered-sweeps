import PowReduce
/-! The period comes from the first power of the prime with a full cap. -/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


variable {e v : ℕ} {n m' c : ℤ}

lemma Threshold.full (h : Threshold p a e) (hn : 0 < n) (hd : z p e ∣ n) :
    Maximum p a n (2*p^a) := by
  have hs := score_lift hn hd (full_score.mp h.1)
  apply (scores _ _ _ _).mpr
  intro w
  refine ⟨score_bound,?_⟩
  intro hw
  obtain ⟨S,hv,hc,he⟩ := hs
  exact ⟨S,hv,hc,hw.trans he⟩

lemma Threshold.which (h : Threshold p a e) (hp : p.Prime) (ha : 0 < a)
    (hn : 0 < n) : Maximum p a n (2*p^a) ↔ z p e ∣ n := by
  refine ⟨?_,h.full hn⟩
  intro he
  by_contra ne
  obtain ⟨j,hj,h1,h2⟩ := split_order ne
  have hs := ((scores _ _ _ _).mp he _).mpr le_rfl
  have hf := full_score.mpr ((cut hp ha hn h1 h2).mp hs)
  exact not_le.mpr hj (h.2 j hf)

lemma Threshold.shift (h : Threshold p a e) (hp : p.Prime) (ha : 0 < a)
    (hn : 0 < n) (hc : 0 < c) (hd : z p e ∣ c) :
    Score p a n v ↔ Score p a (n+c) v := by
  have hnc := add_pos hn hc
  by_cases he : z p e ∣ n
  · have hm := h.full hn he
    have hk := h.full hnc (dvd_add he hd)
    exact ((scores _ _ _ _).mp hm v).trans ((scores _ _ _ _).mp hk v).symm
  obtain ⟨j,hj,h1,h2⟩ := split_order he
  have hd' := dvd_trans (z_dvd p hj.le) hd
  have ht : ¬ z p (j+1) ∣ n+c := by
    intro e'
    exact h2 (by simpa using dvd_sub e' (dvd_trans (z_dvd p hj) hd))
  exact (cut hp ha hn h1 h2).trans (cut hp ha hnc (dvd_add h1 hd') ht).symm

theorem Threshold.periods (h : Threshold p a e) (hp : p.Prime) (ha : 0 < a) (c : ℤ) :
    Period p a c ↔ 0 < c ∧ z p e ∣ c := by
  constructor
  · rintro ⟨hc,hs⟩
    have hn := pos hp e
    have he := (hs _ hn _).mp (h.full hn dvd_rfl)
    have hd := (h.which hp ha (add_pos hn hc)).mp he
    exact ⟨hc,by simpa using dvd_sub hd (dvd_refl (z p e))⟩
  · rintro ⟨hc,hd⟩
    refine ⟨hc,?_⟩
    intro n hn v
    rw [scores,scores]
    simp only [h.shift hp ha hn hc hd]

def LeastPeriod (p a : ℕ) (L : ℤ) : Prop :=
  Period p a L ∧ ∀ d, Period p a d → L ≤ d

theorem Threshold.least (h : Threshold p a e) (hp : p.Prime) (ha : 0 < a) :
    LeastPeriod p a (z p e) := by
  refine ⟨(h.periods hp ha _).mpr ⟨pos hp _,dvd_rfl⟩,?_⟩
  intro d he
  obtain ⟨hd,hd'⟩ := (h.periods hp ha d).mp he
  exact Int.le_of_dvd hd hd'

theorem binary_periods (ha : 0 < a) (c : ℤ) :
    Period 2 a c ↔ 0 < c ∧ (2:ℤ)^(2*a-1) ∣ c :=
  (dyadic_threshold ha).periods Nat.prime_two ha _

theorem binary_period (ha : 0 < a) : LeastPeriod 2 a ((2:ℤ)^(2*a-1)) :=
  (dyadic_threshold ha).least Nat.prime_two ha

theorem odd_period (hp : p.Prime) (hp' : 2 < p) (ha : 0 < a) :
    ∃ e, 2*a ≤ e ∧ e ≤ 3*a-1 ∧ LeastPeriod p a ((p:ℤ)^e) ∧
      (∀ n : ℤ, 0 < n → (Maximum p a n (2*p^a) ↔ (p:ℤ)^e ∣ n)) := by
  obtain ⟨e,he,lo,hi⟩ := odd_threshold hp hp' ha
  exact ⟨e,lo,hi,he.least hp ha,fun _ hn => he.which hp ha hn⟩

end TorusPower
