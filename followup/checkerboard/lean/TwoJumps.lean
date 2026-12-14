import Forced

/-! Cover the two possible sizes of the least fractional part in a
1933-term interval. Near either end of the second circle, change the index. -/
namespace Prellberg
open Board Board.Force
noncomputable section
variable {n : ℕ} {i k : ℤ} {r : Root} {u : Profile}

theorem force_large (a : u.Exact r) (hn : 50000 ≤ n) {X Y Z : ℝ}
    (p : 0 ≤ n*alpha r-k) (x : n*alpha r-k ≤ X)
    (b : 0 ≤ Y) (y : Y ≤ n*u.gamma-i) (z : n*u.gamma-i ≤ Z)
    (g : Good (0.148083*Y-1.96314*X) (0.148084*Z-1.96313*X) (0.79642*X+0.000027)) :
    Forced (alpha r) n := by
  have t : (50000:ℝ) ≤ n := by exact_mod_cast hn
  apply force_box a (by omega) p x b y z _ g
  apply add_le_add le_rfl
  rw [div_le_iff₀ (by linarith : 0 < 3*(n:ℝ))]
  linarith only [t]

theorem first_jump (a : u.Exact r) (hn : 50000 ≤ n)
    (p : 0 ≤ n*alpha r-k) (x : n*alpha r-k ≤ 0.000743)
    (m : 0 ≤ n*u.gamma-i) (w : n*u.gamma-i ≤ 1) :
    Forced (alpha r) n ∨ Forced (alpha r) (n+1139) := by
  by_cases h : 0.072 ≤ n*u.gamma-i ∧ n*u.gamma-i ≤ 0.94
  · exact Or.inl (force_large a hn p x (by norm_num) h.1 h.2 (by
      norm_num [Good,short,long]))
  right
  obtain ⟨lo,hi,gl,gu⟩ := a.frequencies
  have q : ∃ t : ℤ, 0.614 ≤ (↑(n+1139:ℕ):ℝ)*u.gamma-t ∧
      (↑(n+1139:ℕ):ℝ)*u.gamma-t ≤ 0.7461 := by
    rcases lt_or_ge (n*u.gamma-i) 0.072 with t|t
    · refine ⟨i+1506,?_⟩
      push_cast
      constructor <;> linarith only [gl,gu,t,m]
    have f := lt_of_not_ge (fun z => h ⟨t,z⟩)
    refine ⟨i+1507,?_⟩
    push_cast
    constructor <;> linarith only [gl,gu,f,w]
  obtain ⟨t,y,z⟩ := q
  refine force_large a (by omega) (k:=k+1796) (X:=0.0025921) ?_ ?_ (by norm_num) y z (by norm_num [Good,short,long])
  · push_cast
    linarith only [lo,p]
  push_cast
  linarith only [hi,x]

theorem second_jump (a : u.Exact r) (hn : 50768 ≤ n)
    (p : 0 ≤ n*alpha r-k) (x : n*alpha r-k ≤ 0.000369)
    (m : 0 ≤ n*u.gamma-i) (w : n*u.gamma-i ≤ 1) :
    Forced (alpha r) n ∨ Forced (alpha r) (n-397) := by
  by_cases h : 0.036 ≤ n*u.gamma-i ∧ n*u.gamma-i ≤ 0.97
  · exact Or.inl (force_large a (by omega) p x (by norm_num) h.1 h.2 (by
      norm_num [Good,short,long]))
  right
  obtain ⟨lo,hi,gl,gu⟩ := a.frequencies
  have sub : (↑(n-397:ℕ):ℝ)=(n:ℝ)-397 := by rw [Nat.cast_sub (by omega)]; norm_num
  have q : ∃ t : ℤ, 0.81665 ≤ (↑(n-397:ℕ):ℝ)*u.gamma-t ∧
      (↑(n-397:ℕ):ℝ)*u.gamma-t ≤ 0.88275 := by
    rcases lt_or_ge (n*u.gamma-i) 0.036 with t|t
    · refine ⟨i-526,?_⟩
      rw [sub]
      push_cast
      constructor <;> linarith only [gl,gu,t,m]
    have f := lt_of_not_ge (fun z => h ⟨t,z⟩)
    refine ⟨i-525,?_⟩
    rw [sub]
    push_cast
    constructor <;> linarith only [gl,gu,f,w]
  obtain ⟨t,y,z⟩ := q
  refine force_large a (by omega) (k:=k-626) (X:=0.001481) ?_ ?_ (by norm_num) y z (by norm_num [Good,short,long])
  · rw [sub]
    push_cast
    linarith only [hi,p]
  rw [sub]
  push_cast
  linarith only [lo,x]

end
end Prellberg
