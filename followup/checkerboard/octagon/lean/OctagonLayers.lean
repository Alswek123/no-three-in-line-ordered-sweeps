import OctagonBoard

/-! Counting integer diagonal levels. There may be one level fewer than the
    width suggests because the inequalities at the edge are strict. -/
namespace CheckSquare
open Board Board.Grid
noncomputable section

def lineShift (n : ℕ) (e : ℤ) (i : Fin 4) : ℤ := if i=2 then e+1-n else e

def cut (m : ℕ) (z : ℤ) : ℝ := if |z| < (m:ℤ) then 1 else 0

def correction (m b : ℕ) (z : ℤ) : ℝ :=
  ∑ j ∈ Finset.range b, (cut (m+j+1) z - cut m z - cut (m-(j+1)) z)

def bill (n : ℕ) (e : ℤ) (m b : ℕ) (i : Fin 4) (k : ℤ) : ℝ :=
  if i.val < 2 then 0 else correction m b (2*k+lineShift n e i)

variable {n m b : ℕ} {e : ℤ} {i : Fin 4}

theorem interval_card (m : ℕ) (z : ℤ) :
    let I := Finset.Ico (1+(- (m:ℤ)-z)/2) (((m:ℤ)-z+1)/2)
    (∀ k : ℤ, k ∈ I ↔ |2*k+z| < (m:ℤ)) ∧
      m ≤ I.card + 1 ∧ I.card ≤ m := by
  dsimp
  simp only [Int.card_Ico,Finset.mem_Ico,abs_lt]
  constructor
  · intro k
    omega
  omega

theorem hits (hi : 2 ≤ i.val) {k : ℤ}
    (hk : |2*k+lineShift n e i| < (n:ℤ)) : k ∈ levels n e i := by
  rw [abs_lt] at hk
  have c : i=2 ∨ i=3 := by omega
  unfold levels
  rcases c with rfl|rfl
  · simp [lineShift] at hk
    let a := max 0 (2*k+e+1-(n:ℤ))
    refine Finset.mem_image.mpr ⟨(a,2*k+e-a),?_,?_⟩
    · rw [on_board]
      unfold a
      omega
    simp [level]
  · simp [lineShift] at hk
    let a := max 0 (2*k+e)
    refine Finset.mem_image.mpr ⟨(a,a-(2*k+e)),?_,?_⟩
    · rw [on_board]
      unfold a
      omega
    simp [level]

theorem cut_count (n m : ℕ) (e : ℤ) (hi : 2 ≤ i.val) :
    let v := ∑ k ∈ levels n e i, cut m (2*k+lineShift n e i)
    v ≤ m ∧ (m ≤ n → (m:ℝ)-1 ≤ v) := by
  obtain ⟨h,l,u⟩ := interval_card m (lineShift n e i)
  let I := Finset.Ico (1+(- (m:ℤ)-lineShift n e i)/2) (((m:ℤ)-lineShift n e i+1)/2)
  let J := (levels n e i).filter (fun k => |2*k+lineShift n e i| < (m:ℤ))
  have a : J ⊆ I := fun k hk => (h k).mpr (Finset.mem_filter.mp hk).2
  change (∑ k ∈ levels n e i, cut m (2*k+lineShift n e i)) ≤ (m:ℝ) ∧ _
  simp only [cut,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  constructor
  · exact_mod_cast (Finset.card_le_card a).trans u
  intro hm
  have d : I ⊆ J := by
    intro k hk
    have z := (h k).mp hk
    exact Finset.mem_filter.mpr ⟨hits hi (z.trans_le (by omega)),z⟩
  rw [sub_le_iff_le_add]
  exact_mod_cast (show m ≤ J.card+1 by
    have := Finset.card_le_card d
    change m ≤ I.card+1 at l
    omega)

theorem correction_sum (e : ℤ) (hi : 2 ≤ i.val) (hm : m ≤ n) (b : ℕ) :
    ∑ k ∈ levels n e i, correction m b (2*k+lineShift n e i) ≤
      (b:ℝ)*(-(m:ℝ)+b+3) := by
  induction b with
  | zero => simp [correction]
  | succ b ih =>
    have x := (cut_count n (m+b+1) e hi).1
    have y := (cut_count n m e hi).2 hm
    have z := (cut_count n (m-(b+1)) e hi).2 (by omega)
    have v : (m:ℝ)-(b+1) ≤ (↑(m-(b+1)):ℝ) := by
      rw [sub_le_iff_le_add]
      exact_mod_cast (show m ≤ m-(b+1)+(b+1) by omega)
    have a : ∀ t : ℤ, correction m (b+1) t = correction m b t +
        (cut (m+b+1) t - cut m t - cut (m-(b+1)) t) :=
      fun t => Finset.sum_range_succ _ _
    simp only [a,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    push_cast at x ⊢
    linarith only [x,y,z,ih,v]

theorem bill_cost (e : ℤ) (hm : m ≤ n) (b : ℕ) :
    invoice n e (bill n e m b) ≤ 4*(b:ℝ)*(-(m:ℝ)+b+3) := by
  rw [invoice,Fin.sum_univ_four]
  have c : ∀ i : Fin 4, 2 ≤ i.val →
      ∑ k ∈ levels n e i, bill n e m b i k ≤ (b:ℝ)*(-(m:ℝ)+b+3) := by
    intro i hi
    simpa only [bill,if_neg (not_lt.mpr hi)] using correction_sum e hi hm b
  have l : ∀ i : Fin 4, i.val < 2 → ∑ k ∈ levels n e i, bill n e m b i k = 0 := by
    intro i hi
    simp [bill,hi]
  rw [l 0 (by decide),l 1 (by decide)]
  linarith only [c 2 (by decide),c 3 (by decide)]
end
end CheckSquare
