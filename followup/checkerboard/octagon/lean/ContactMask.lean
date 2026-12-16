import ContactStability
import OctagonOdd

namespace ContactBoard
open Board Board.Profile Prellberg Prellberg.Conic
open CheckSquare
noncomputable section
open scoped Classical

/-- Cell centres of the ordinary lattice with mesh z/m. -/
def atCell (z : ℝ) (m : ℕ) (i : ℤ) := (z/2)*(2*(i:ℝ)+1-m)/m

def mask (u : Profile) (z : ℝ) (m : ℕ) :=
  (octagon m ⌊(2*m:ℝ)/z⌋₊).filter (fun q =>
    u.contacts (atCell z m q.1) (atCell z m q.2))

def M (u : Profile) (z : ℝ) (m : ℕ) := most (mask u z m)

theorem m_le (u : Profile) (z : ℝ) (m : ℕ) : M u z m ≤ O z m := by
  obtain ⟨T,h,l,d⟩ := isMax (mask u z m)
  unfold M O
  rw [← d]
  exact bound (h.trans (Finset.filter_subset _ _)) l

def embed (m n : ℕ) (q : Point) :=
  (q.1+q.2+1-(m:ℤ)+(n:ℤ)/2, q.1-q.2+(n:ℤ)/2)

theorem embed_inj (m n : ℕ) : Function.Injective (embed m n) := by
  intro p q eq
  simp only [embed,Prod.mk.injEq] at eq
  exact Prod.ext (by omega) (by omega)

lemma embed_sub {m n k : ℕ} (hk : k ≤ n) (hn : (n:ℤ)%2=1)
    {q : Point} (h : q ∈ octagon m k) :
    embed m n q ∈ cells n ((1-(m:ℤ))%2) := by
  have b := (Finset.mem_filter.mp h).2
  simp only [abs_le] at b
  simp only [embed,cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico]
  omega

theorem embed_legal (m n : ℕ) {T : Finset Point} (l : noThree T) :
    noThree (T.image (embed m n)) := by
  intro x hx y hy z hz xy xz yz d
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
  refine l p hp q hq v hv (fun h => xy (congrArg _ h)) (fun h => xz (congrArg _ h))
    (fun h => yz (congrArg _ h)) ?_
  have a : Prellberg.Conic.det (embed m n p) (embed m n q) (embed m n v) =
      -2 * Prellberg.Conic.det p q v := by
    simp only [embed,Prellberg.Conic.det]
    ring
  rw [d] at a
  omega

theorem embed_eq {n : ℕ} (hn : (n:ℤ)%2=1) (m : ℕ) (q : Point) :
    a n (embed m n q) = 2*q.1+1-(m:ℤ) ∧ b (embed m n q) = 2*q.2+1-(m:ℤ) := by
  unfold a b embed
  dsimp
  omega

theorem diamond_bound {m : ℕ} {q : Point} {z : ℝ} (hz : 0 < z) (hm : 1 ≤ m)
    (h : q ∈ octagon m ⌊(2*m:ℝ)/z⌋₊) :
    |atCell z m q.1| + |atCell z m q.2| ≤ 1 := by
  have a := (Finset.mem_filter.mp h).2
  have c : (↑⌊(2*m:ℝ)/z⌋₊:ℝ) ≤ 2*m/z := Nat.floor_le (by positivity)
  have l : |2*((q.1:ℝ)+q.2+1-m)| ≤ 2*m/z :=
    le_trans (by exact_mod_cast a.1) c
  have v : |2*((q.1:ℝ)-q.2)| ≤ 2*m/z :=
    le_trans (by exact_mod_cast a.2) c
  have b : |2*(q.1:ℝ)+1-m| + |2*(q.2:ℝ)+1-m| ≤ 2*m/z := by
    rw [abs_le] at l v
    rw [abs_eq_max_neg,abs_eq_max_neg]
    simp only [max_def]
    split_ifs <;> linarith
  unfold atCell
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < z/2),
    abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),← add_div,← mul_add,
    div_le_iff₀ (by positivity : 0 < (m:ℝ))]
  linarith only [(le_div_iff₀ hz).mp b]

end
end ContactBoard
