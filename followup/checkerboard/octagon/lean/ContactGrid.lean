import ContactFaces
import ContactStrips

namespace ContactBoard
open Board Board.Profile Prellberg.Conic
noncomputable section

def a (n : ℕ) (q : Point) := q.1+q.2+1-(n:ℤ)
def b (q : Point) := q.1-q.2
def x (n : ℕ) (q : Point) := 2*q.1+1-(n:ℤ)
def y (n : ℕ) (q : Point) := 2*q.2+1-(n:ℤ)
def R (n : ℕ) (q : Point) := (a n q:ℝ)/n
def V (n : ℕ) (q : Point) := (b q:ℝ)/n

theorem four (n : ℕ) : straight (a n) ∧ straight b ∧ straight (x n) ∧ straight (y n) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j k hj hk
    unfold Prellberg.Conic.det
    unfold a at hj hk
    rw [show j.2=i.1+i.2-j.1 by omega,show k.2=i.1+i.2-k.1 by omega]
    ring
  · intro i j k hj hk
    unfold Prellberg.Conic.det
    unfold b at hj hk
    rw [show j.2=j.1-i.1+i.2 by omega,show k.2=k.1-i.1+i.2 by omega]
    ring
  · intro i j k hj hk
    unfold x at hj hk
    simp [Prellberg.Conic.det,show j.1=i.1 by omega,show k.1=i.1 by omega]
  · intro i j k hj hk
    unfold y at hj hk
    simp [Prellberg.Conic.det,show j.2=i.2 by omega,show k.2=i.2 by omega]

theorem diagonal_pair (n : ℕ) (q : Point) :
    let i := first (R n q) (V n q)
    let j := last (R n q) (V n q)
    (i=face n (a n q) ∧ j=face n (b q)) ∨
    (i=face n (b q) ∧ j=face n (a n q)) := by
  unfold first last
  have c (p : ℤ) : face n p = 1-|(p:ℝ)/n| := by
    rw [face,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  rw [c,c]
  rcases le_total |R n q| |V n q| with h|h
  · rw [max_eq_right h,min_eq_left h]
    exact .inr ⟨rfl,rfl⟩
  rw [max_eq_left h,min_eq_right h]
  exact .inl ⟨rfl,rfl⟩

theorem forms (n : ℕ) (q : Point) :
    R n q+V n q=(x n q:ℝ)/n ∧ R n q-V n q=(y n q:ℝ)/n := by
  unfold R V a b x y
  push_cast
  constructor <;> ring

lemma axes (p : ℝ × ℝ) :
    let i := first p.1 p.2
    let j := last p.1 p.2
    (i+j-1=1-|p.1+p.2| ∧ 1+i-j=1-|p.1-p.2|) ∨
    (i+j-1=1-|p.1-p.2| ∧ 1+i-j=1-|p.1+p.2|) := by
  have l : first p.1 p.2+last p.1 p.2-1 = 1-(|p.1|+|p.2|) := by
    unfold first last
    linarith only [max_add_min |p.1| |p.2|]
  have g : 1+first p.1 p.2-last p.1 p.2 = 1- |(|p.1|-|p.2|)| := by
    unfold first last
    rcases le_total |p.2| |p.1| with s|s
    · rw [max_eq_left s,min_eq_right s,abs_of_nonneg (sub_nonneg.mpr s)]
      ring
    rw [max_eq_right s,min_eq_left s,abs_of_nonpos (sub_nonpos.mpr s)]
    ring
  dsimp only
  rw [l,g]
  rcases le_total 0 p.1 with x|x <;> rcases le_total 0 p.2 with y|y
  · left
    rw [abs_of_nonneg x,abs_of_nonneg y,abs_of_nonneg (add_nonneg x y)]
    exact ⟨rfl,rfl⟩
  · right
    rw [abs_of_nonneg x,abs_of_nonpos y,abs_of_nonneg (sub_nonneg.mpr (y.trans x)),sub_neg_eq_add,
        sub_eq_add_neg]
    exact ⟨rfl,rfl⟩
  · right
    rw [abs_of_nonpos x,abs_of_nonneg y,abs_of_nonpos (sub_nonpos.mpr (x.trans y)),
        show -p.1-p.2 = -(p.1+p.2) by ring,abs_neg]
    exact ⟨by ring,rfl⟩
  left
  rw [abs_of_nonpos x,abs_of_nonpos y,abs_of_nonpos (add_nonpos x y),
    show -p.1- -p.2 = -(p.1-p.2) by ring,abs_neg]
  exact ⟨by ring,rfl⟩


theorem axes_pair (n : ℕ) (q : Point) :
    let i := first (R n q) (V n q)
    let j := last (R n q) (V n q)
    (i+j-1=face n (x n q) ∧ 1+i-j=face n (y n q)) ∨
    (i+j-1=face n (y n q) ∧ 1+i-j=face n (x n q)) := by
  have h := axes (R n q,V n q)
  dsimp only at h
  rw [(forms n q).1,(forms n q).2,abs_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at h
  exact h

end
end ContactBoard
