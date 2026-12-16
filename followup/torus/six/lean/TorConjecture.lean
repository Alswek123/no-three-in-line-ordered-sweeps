import TorThree
import TorWitness
import TorPrimitive

/-! The precise positive-k assertion on page 4 of arXiv:1901.09012v2. -/
namespace TorusSix

def Maximum (m n : ℤ) (v : ℕ) : Prop :=
  (∀ S, Valid m n S → NoThree m n S → S.card ≤ v) ∧
  (∃ S, Valid m n S ∧ NoThree m n S ∧ S.card = v)

theorem exact_iff {m n : ℤ} {v : ℕ} : Exact m n v ↔ Maximum m n v := by
  simp only [Exact,Maximum,cap_iff]

theorem eight_family {m : ℤ} (hm : 0 < m) (h2 : 2 ∣ m) (h3 : ¬ 3 ∣ m) :
    Maximum 6 (3*m) 8 := by
  apply exact_iff.mp
  exact ⟨fun _ _ h => upper_eight h h3,has6.lift (by omega) (mul_dvd_mul_left 3 h2)⟩

lemma cop_pow2 (k : ℕ) : IsCoprime 3 ((2:ℤ)^k) := by
  induction k with
  | zero => exact ⟨0,1,by decide⟩
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul_right (cop3 (by decide))

theorem skotnica (k : ℕ) (hk : 0 < k) : Maximum 6 (3*2^k) 8 := by
  apply eight_family (pow_pos (by decide) _)
  · exact dvd_pow_self _ (Nat.ne_of_gt hk)
  · intro hd
    have h := (cop_pow2 k).dvd_of_dvd_mul_left (show (3:ℤ) ∣ 2^k*1 by simpa)
    exact absurd h (by decide)

end TorusSix
