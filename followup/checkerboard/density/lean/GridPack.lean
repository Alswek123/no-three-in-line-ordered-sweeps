import GridScore
import GridGroups

namespace GridDensity
open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000

theorem robust (b s t : Finset Site) (cov : Covers b s t) (l : Legal s)
    (D : ℤ) (bx : Box t D) (k : ℕ) (ht : 0 < t.card)
    (f : Site → ℚ) (C : ℚ) (hc : 0 ≤ C) (top : ∀ z ∈ b, f z ≤ C)
    (margin : (s.card:ℚ) + 100*C*k < (11865/100000:ℚ)*t.card)
    (h : (2411865/100000:ℚ)*(t.card:ℚ)^2 ≤ score b s t f) :
    Groups s D k := by
  refine extract s t D bx k l ?_
  intro r sub size
  by_contra poor
  have x := score_drop b s t r cov sub f C top
  have y := score_if_few b r t (fun a ha => cov a (sub ha)) poor f
  have kt : (0:ℚ) < t.card := by exact_mod_cast ht
  have rc : (r.card:ℚ) ≤ s.card := by exact_mod_cast card_le_card sub
  have sz : (s.card:ℚ) ≤ r.card + 50*(k:ℚ) := by exact_mod_cast size
  have ok := mul_le_mul_of_nonneg_left sz (show 0 ≤ 2*C*t.card by positivity)
  linarith only [x,y,h,ok,mul_lt_mul_of_pos_left margin kt,
    mul_le_mul_of_nonneg_left rc kt.le]

theorem radius_small (n a : ℕ) (b s : Finset Site) (l : Legal s)
    (ha : 1000 ≤ a) (hu : 169*n < 25*(a+1)^2) (hm : 50*s.card ≤ 79*n)
    (cov : Covers b s (shifts a)) (f : Site → ℚ) (C : ℚ)
    (hc : 0 ≤ C) (top : ∀ z ∈ b, f z ≤ C) (peak : C*n ≤ 125*(shifts a).card)
    (h : (2411865/100000:ℚ)*((shifts a).card:ℚ)^2 ≤ score b s (shifts a) f) :
    Groups s (2*a) (n / 13000000) := by
  have p : 0 < (shifts a).card := by
    rw [shifts_count]
    have : 0 < a := by omega
    positivity
  refine robust b s (shifts a) cov l _ (shift_box a) _ p f C hc top ?_ h
  have u : (0:ℚ) < (shifts a).card := by exact_mod_cast p
  have v : 17*(s.card:ℚ) ≤ 2*(shifts a).card := by exact_mod_cast long_enough n a _ ha hu hm
  have sz : (13000000:ℚ)*((n / 13000000 : ℕ):ℚ) ≤ n := by
    exact_mod_cast (Nat.mul_div_le n 13000000)
  linarith only [u,v,peak,mul_le_mul_of_nonneg_left sz hc]

theorem radius_ten (n a : ℕ) (b s : Finset Site) (l : Legal s)
    (ha : 1000 ≤ a) (hu : 25*n < (a+1)^2) (hm : 50*s.card ≤ 79*n)
    (cov : Covers b s (shifts a)) (f : Site → ℚ) (C : ℚ)
    (hc : 0 ≤ C) (top : ∀ z ∈ b, f z ≤ C) (peak : C*n ≤ 125*(shifts a).card)
    (h : (2411865/100000:ℚ)*((shifts a).card:ℚ)^2 ≤ score b s (shifts a) f) :
    Groups s (2*a) (n / 150000) := by
  have p : 0 < (shifts a).card := by
    rw [shifts_count]
    have : 0 < a := by omega
    positivity
  refine robust b s (shifts a) cov l _ (shift_box a) _ p f C hc top ?_ h
  have u : (0:ℚ) < (shifts a).card := by exact_mod_cast p
  have j : 31*s.card ≤ (shifts a).card := by
    rw [shifts_count]
    have sq := Nat.mul_le_mul_left a ha
    nlinarith
  have v : 31*(s.card:ℚ) ≤ (shifts a).card := by exact_mod_cast j
  have sz : (150000:ℚ)*((n / 150000 : ℕ):ℚ) ≤ n := by
    exact_mod_cast (Nat.mul_div_le n 150000)
  linarith only [u,v,peak,mul_le_mul_of_nonneg_left sz hc]

end GridDensity
