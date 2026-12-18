import ArcBoard

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open scoped Classical
noncomputable section

/-- There is an arc colouring using at most k common colours. -/
def Uses (n k : ℕ) : Prop := ListSolvable (@Triple n) (fun _ => (univ : Finset (Fin k)))

def ChoiceBound (n k : ℕ) : Prop := ∀ (C : Type) [Fintype C] [DecidableEq C]
    (A : Site n → Finset C), (∀ i, k ≤ (A i).card) → ListSolvable Triple A

def Preparation (n k : ℕ) : Prop := ∀ (C : Type) [Fintype C] [DecidableEq C]
    (A : Site n → Finset C), (∀ i, k ≤ (A i).card) →
      ∃ T R b, Prepared Triple A T R b

theorem choice_of_preparation {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (p : Preparation n k) : ChoiceBound n k := by
  intro C _ _ A ha
  obtain ⟨T,R,b,w⟩ := p C A ha
  obtain ⟨d,_⟩ := card_pos.mp (lt_of_lt_of_le hk (ha (⟨0,hn⟩,⟨0,hn⟩)))
  exact finish Triple A d board_rotate board_distinct w

theorem uses_of_choice {n k : ℕ} (p : ChoiceBound n k) : Uses n k := by
  exact p (Fin k) (fun _ => univ) (by simp)

theorem uses_all (n : ℕ) : Uses n (n*n) := by
  have h : Fintype.card (Site n) = n*n := by simp [Site]
  let e := Fintype.equivFinOfCardEq h
  exact ⟨e, fun _ _ => mem_univ _, fun _ _ _ _ _ _ he eq => (he.1 (e.injective eq)).elim⟩

def arcNumber (n : ℕ) := Nat.find (show ∃ k, Uses n k from ⟨_,uses_all n⟩)

theorem min_le {n k : ℕ} (p : ChoiceBound n k) : arcNumber n ≤ k := by
  unfold arcNumber
  exact Nat.find_min' _ (uses_of_choice p)

/-- Isolate the asymptotic input as a hypothesis. -/
theorem gap_of_preparation
    (prep : ∃ N : ℕ, ∀ n ≥ N, Preparation n (7*n/10)) :
    ∃ N : ℕ, ∀ n ≥ N, 3*n ≤ 10 * (n - arcNumber n) := by
  obtain ⟨N,h⟩ := prep
  refine ⟨N+2, fun n hn => ?_⟩
  have a := min_le (choice_of_preparation (n:=n) (k:=7*n/10)
    (by omega) (by omega) (h n (by omega)))
  omega

theorem diverges_of_preparation
    (prep : ∃ N : ℕ, ∀ n ≥ N, Preparation n (7*n/10)) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B < n - arcNumber n := by
  obtain ⟨N,h⟩ := gap_of_preparation prep
  refine fun B => ⟨N+4*B+1,fun n hn => ?_⟩
  have hu := h n (by omega)
  omega

end
end ArcColour
