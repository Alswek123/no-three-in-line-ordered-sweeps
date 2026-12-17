import PowUpper
import PowLower

/-! Full-size thresholds at prime powers. -/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


theorem dyadic (ha : 0 < a) : Full 2 a b ↔ 2*a-1 ≤ b := by
  constructor
  · intro h
    have hb := Full.le Nat.prime_two h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
    obtain ⟨S,hv,hc,he⟩ := h
    exact binary_lower ha hc he hv
  · intro hb
    exact fill Nat.prime_two ha (by simpa [width,step] using hb)

theorem odd_need (hp : p.Prime) (hp' : 2 < p) (ha : 0 < a)
    (h : Full p a b) : 2*a ≤ b := by
  have hb := Full.le hp h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨S,hv,hc,he⟩ := h
  exact odd_lower hp hp' ha hc he hv

theorem odd_have (hp : p.Prime) (hp' : 2 < p) (ha : 0 < a)
    (hb : 3*a-1 ≤ b) : Full p a b :=
  fill hp ha (by simpa [width,step,hp'.ne'] using hb)

def Threshold (p a e : ℕ) : Prop :=
  Full p a e ∧ ∀ j, Full p a j → e ≤ j

theorem dyadic_threshold (ha : 0 < a) : Threshold 2 a (2*a-1) :=
  ⟨(dyadic ha).mpr le_rfl,fun _ h => (dyadic ha).mp h⟩

theorem odd_threshold (hp : p.Prime) (hp' : 2 < p) (ha : 0 < a) :
    ∃ e, Threshold p a e ∧ 2*a ≤ e ∧ e ≤ 3*a-1 := by
  classical
  have hf : Full p a (3*a-1) := odd_have hp hp' ha le_rfl
  have he : ∃ e, Full p a e := ⟨_,hf⟩
  have hm := Nat.find_spec he
  exact ⟨Nat.find he,⟨hm,fun j h => Nat.find_min' he h⟩,
    odd_need hp hp' ha hm,Nat.find_min' he hf⟩

end TorusPower
