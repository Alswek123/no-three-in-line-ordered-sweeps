import CSqSurplus
import CSqGrowth
/-! Every fixed relative excess forces more than n^(2-1/k) damaged ordered pairs. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

variable {q : ℕ} {e : ℤ}

lemma enough (hp : 0 < q) (h : (q+1)*n ≤ q*S.card) : n ≤ S.card := by
  apply Nat.le_of_mul_le_mul_left _ hp
  exact (Nat.mul_le_mul_right n (Nat.le_succ q)).trans h

theorem square_many (hq : 0 < q) (hk : 0 < k) (hn : cutoff (scale q) k < n)
    (hs : (q+1)*n ≤ q*S.card) : n^(2*k-1) < (bad n n S).card^k :=
  many_bad hk hn le_rfl (enough hq hs) (surplus_square (Nat.zero_lt_of_lt hn) hq hs)

theorem colour_many (hq : 0 < q) (hk : 0 < k) (hn : cutoff (scale q) k < n)
    (he : Mono S e) (hs : (q+1)*n ≤ q*S.card) :
    n^(2*k-1) < (bad (2*n) (2*n) S).card^k :=
  many_bad hk hn le_rfl (enough hq hs) (surplus_colour (Nat.zero_lt_of_lt hn) hq he hs)


theorem all_lengths (hq : 0 < q) (hk : 0 < k) (hn : cutoff (scale q) k < S.card)
    (hm : 0 < m) (hs : (q+1)*m ≤ q*S.card) :
    S.card^(2*k-1) < (bad m m S).card^k ∧
    (∀ e, Mono S e → S.card^(2*k-1) < (bad (2*m) (2*m) S).card^k) :=
  ⟨many_bad hk hn (enough hq hs) le_rfl (surplus_square hm hq hs),
    fun _ he => many_bad hk hn (enough hq hs) le_rfl (surplus_colour hm hq he hs)⟩

/-- Simultaneous upper bound for caps on square tori and on one colour.
There is no restriction on n beyond the size threshold. -/
theorem cap_limit (hq : 0 < q) :
    ∃ M : ℕ, ∀ n > M, ∀ S : Board,
      (NoThree n n S ∨ (∃ e, Mono S e) ∧ NoThree (↑(2*n:ℕ)) (↑(2*n:ℕ)) S) →
      q*S.card < (q+1)*n := by
  refine ⟨cutoff (scale q) 1,?_⟩
  intro n hn S h
  by_contra! hu
  rcases h with h|⟨⟨e,he⟩,h⟩
  · have hh := square_many hq (by decide : 0 < 1) hn hu
    rw [bad_empty h,card_empty,pow_one] at hh
    exact Nat.not_lt_zero _ hh
  · have hh := colour_many hq (by decide : 0 < 1) hn he hu
    rw [bad_empty h,card_empty,pow_one] at hh
    exact Nat.not_lt_zero _ hh

theorem supersaturation (q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    ∃ M : ℕ, ∀ n > M, ∀ S : Board, (q+1)*n ≤ q*S.card →
      n^(2*k-1) < (bad n n S).card^k ∧
      (∀ e : ℤ, Mono S e → n^(2*k-1) < (bad (2*n) (2*n) S).card^k) :=
  ⟨cutoff (scale q) k,fun _ hn _ hs =>
    ⟨square_many hq hk hn hs,fun _ he => colour_many hq hk hn he hs⟩⟩

end
end TorusCount
