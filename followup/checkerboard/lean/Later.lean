import TwoJumps

/-! A minimizer argument needs only two rational approximations to alpha.
The second phase can be corrected with just one extra index. -/
namespace Prellberg
open Board
noncomputable section

def Window (z : ℝ) (N : ℕ) : Prop :=
  ∃ n : ℕ, N ≤ n ∧ n < N+1933 ∧ Forced z n

theorem later {u : Profile} {r : Root} (a : u.Exact r) {N : ℕ} (hN : 50000 ≤ N) :
    Window (alpha r) N := by
  let S := Finset.Ico N (N+1933)
  have ne : S.Nonempty := ⟨N,Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨n,hn,q⟩ := Finset.exists_min_image S (fun k : ℕ => Int.fract (k*alpha r)) ne
  obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hn
  have p : 0 ≤ n*alpha r-⌊n*alpha r⌋ := Int.fract_nonneg _
  have m : 0 ≤ n*u.gamma-⌊n*u.gamma⌋ := Int.fract_nonneg _
  have w : n*u.gamma-⌊n*u.gamma⌋ ≤ 1 := (Int.fract_lt_one _).le
  have bad (k : ℕ) (hk : N ≤ k) (hu : k < N+1933) (j : ℤ)
      (hz : (j:ℝ) ≤ k*alpha r) :
      n*alpha r-⌊n*alpha r⌋ ≤ k*alpha r-j := by
    have h := q k (Finset.mem_Ico.mpr ⟨hk,hu⟩)
    exact h.trans (sub_le_sub_left (by exact_mod_cast Int.le_floor.mpr hz) _)
  obtain ⟨l,u₁,_⟩ := a.frequencies
  rcases lt_or_ge n (N+768) with t|t
  · have e : n*alpha r-⌊n*alpha r⌋ ≤ 0.000743 := by
      by_contra! g
      have b := bad (n+1165) (by omega) (by omega) (⌊n*alpha r⌋+1837)
        (by push_cast; linarith only [g,l])
      push_cast at b
      linarith only [b,u₁]
    rcases first_jump a (by omega : 50000 ≤ n) p e m w with f|f
    · exact ⟨n,lo,hi,f⟩
    exact ⟨n+1139,by omega,by omega,f⟩
  have sub : (↑(n-768:ℕ):ℝ)=(n:ℝ)-768 := by rw [Nat.cast_sub (by omega)]; norm_num
  have e : n*alpha r-⌊n*alpha r⌋ ≤ 0.000369 := by
    by_contra! g
    have b := bad (n-768) (by omega) (by omega) (⌊n*alpha r⌋-1211)
      (by rw [sub]; push_cast; linarith only [g,u₁])
    rw [sub] at b
    push_cast at b
    linarith only [b,l]
  rcases second_jump a (by omega : 50768 ≤ n) p e m w with f|f
  · exact ⟨n,lo,hi,f⟩
  exact ⟨n-397,by omega,by omega,f⟩

end
end Prellberg
