import SqEven
/-!
Over odd primes a graph at exponent four cannot exist.
The witness at exponent five and the period argument give equality.
-/
namespace TorusPower
open TorusSix Finset
namespace Square
variable {p : ℕ} {P Q R A B : Pt} {S T : Board} {s t : ℤ}


theorem impossible (h : Scheme p S) : False := by
  obtain ⟨P,hP,ht⟩ := tight_exists h
  obtain ⟨R,hR,hn⟩ := exterior h hP ht
  obtain ⟨t,hm,he⟩ := far_exist h.prime (gmem.mp hR).2
    (fun d => hn (bmem.mpr ⟨gsub hR,d⟩))
  have hr : R ∈ beam S p P t := beam_mem.mpr ⟨gsub hR,he.red⟩
  have lb := beam_lb h hP ht hr (fun u => hn (csub u))
  have all : ∀ Q ∈ beam S p P t, Tight p S Q := by
    intro Q hQ
    have hg := beam_sub hQ
    have hq := gsub hg
    have hb := beam_ub h hq t
    rw [beam_eq hQ] at hb
    have small : (cell S p P).card ≤ (cell S p Q).card := by omega
    have hv := Nat.mul_le_mul_left p small
    have f := far_formula h hP
    have g := far_formula h hq
    rw [eq_g hg] at g
    unfold Tight at ht ⊢
    omega
  have a := even_beam h hm all
  have b := even_cell h hP ht
  have ub := beam_ub h hP t
  have c := h.odd_mod
  omega

end Square

variable {p b : ℕ}

theorem no_four (hp : p.Prime) (ho : 2 < p) : ¬ Full p 2 4 := by
  intro h
  obtain ⟨_,hs⟩ := Square.from_full hp ho h
  exact Square.impossible hs

theorem odd_square_full (hp : p.Prime) (ho : 2 < p) :
    Full p 2 b ↔ 5 ≤ b := by
  constructor
  · intro h
    have hr := odd_need (a:=2) hp ho (by decide) h
    by_contra! hl
    exact no_four hp ho ((show b = 4 by omega) ▸ h)
  · exact odd_have (a:=2) hp ho (by decide)

theorem odd_square_threshold (hp : p.Prime) (ho : 2 < p) : Threshold p 2 5 :=
  ⟨(odd_square_full hp ho).mpr le_rfl,fun _ h => (odd_square_full hp ho).mp h⟩

theorem odd_square_period (hp : p.Prime) (ho : 2 < p) :
    LeastPeriod p 2 ((p:ℤ)^5) :=
  (odd_square_threshold hp ho).least hp (by decide)

theorem odd_square_periods (hp : p.Prime) (ho : 2 < p) (d : ℤ) :
    Period p 2 d ↔ 0 < d ∧ (p:ℤ)^5 ∣ d :=
  (odd_square_threshold hp ho).periods hp (by decide) _

theorem odd_square_all (hp : p.Prime) (ho : 2 < p) (n : ℤ) (hn : 0 < n) :
    Maximum p 2 n (2*p^2) ↔ (p:ℤ)^5 ∣ n :=
  (odd_square_threshold hp ho).which hp (by decide) hn

end TorusPower
