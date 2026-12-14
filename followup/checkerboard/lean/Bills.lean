import Cash
import Lattice

namespace Board.Cash

set_option maxHeartbeats 4000000

theorem size2 : excludes 2 4 0 ∧ excludes 2 4 1 := by
  constructor <;> decide +kernel

theorem size3 : excludes 3 5 0 ∧ excludes 3 5 1 := by
  constructor <;> decide +kernel

theorem size5 : excludes 5 8 0 := by decide +kernel

theorem size12 : excludes 12 19 0 ∧ excludes 12 19 1 := by
  constructor <;> decide +kernel

theorem size19 : excludes 19 30 0 ∧ excludes 19 30 1 := by
  constructor <;> decide +kernel

theorem size26 : excludes 26 41 0 ∧ excludes 26 41 1 := by
  constructor <;> decide +kernel

theorem size52 : excludes 52 82 0 ∧ excludes 52 82 1 := by
  constructor <;> decide +kernel

theorem size78 : excludes 78 123 0 ∧ excludes 78 123 1 := by
  constructor <;> decide +kernel

theorem size104 : excludes 104 164 0 ∧ excludes 104 164 1 := by
  constructor <;> decide +kernel

theorem size130 : excludes 130 205 0 ∧ excludes 130 205 1 := by
  constructor <;> decide +kernel

theorem size397 : excludes 397 626 0 ∧ excludes 397 626 1 := by
  constructor <;> decide +kernel

theorem size423 : excludes 423 667 0 ∧ excludes 423 667 1 := by
  constructor <;> decide +kernel

theorem size1165 : excludes 1165 1837 0 ∧ excludes 1165 1837 1 := by
  constructor <;> decide +kernel

theorem size1933 : excludes 1933 3048 0 ∧ excludes 1933 3048 1 := by
  constructor <;> decide +kernel

theorem size2701 : excludes 2701 4259 0 ∧ excludes 2701 4259 1 := by
  constructor <;> decide +kernel

theorem checked {n k : ℕ} {e : ℤ} (h : Short.marked n k) (hn : n ≠ 1)
    (he : e=0 ∨ e=1) (exception : ¬(n=5 ∧ e=1)) : excludes n k e := by
  unfold Short.marked at h
  rcases h with h|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩|⟨p,q⟩
  · omega
  · have hn' : n = 2 := by omega
    have hk' : k = 4 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size2.1
    · exact size2.2
  · have hn' : n = 3 := by omega
    have hk' : k = 5 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size3.1
    · exact size3.2
  · have hn' : n = 5 := by omega
    have hk' : k = 8 := by omega
    subst n k
    have : e = 0 := by omega
    exact this.symm ▸ size5
  · have hn' : n = 12 := by omega
    have hk' : k = 19 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size12.1
    · exact size12.2
  · have hn' : n = 19 := by omega
    have hk' : k = 30 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size19.1
    · exact size19.2
  · have hn' : n = 26 := by omega
    have hk' : k = 41 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size26.1
    · exact size26.2
  · have hn' : n = 52 := by omega
    have hk' : k = 82 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size52.1
    · exact size52.2
  · have hn' : n = 78 := by omega
    have hk' : k = 123 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size78.1
    · exact size78.2
  · have hn' : n = 104 := by omega
    have hk' : k = 164 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size104.1
    · exact size104.2
  · have hn' : n = 130 := by omega
    have hk' : k = 205 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size130.1
    · exact size130.2
  · have hn' : n = 397 := by omega
    have hk' : k = 626 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size397.1
    · exact size397.2
  · have hn' : n = 423 := by omega
    have hk' : k = 667 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size423.1
    · exact size423.2
  · have hn' : n = 1165 := by omega
    have hk' : k = 1837 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size1165.1
    · exact size1165.2
  · have hn' : n = 1933 := by omega
    have hk' : k = 3048 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size1933.1
    · exact size1933.2
  · have hn' : n = 2701 := by omega
    have hk' : k = 4259 := by omega
    subst n k
    rcases he with rfl|rfl
    · exact size2701.1
    · exact size2701.2

end Board.Cash
