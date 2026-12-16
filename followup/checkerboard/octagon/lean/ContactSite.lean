import ContactEdges
import OctagonQuadratic

namespace ContactBoard
open Board Board.Profile Board.Grid Prellberg Prellberg.Conic
noncomputable section

variable {n : ℕ} {e : ℤ} {u : Profile} {r : Root}

def keep (u : Profile) (n : ℕ) (q : Point) := u.contacts (R n q) (V n q)

theorem point_inside (hn : 1 ≤ n) (q : Site n e) : |R n q.val|+|V n q.val| ≤ 1 := by
  have h := q.property
  simp only [Board.Grid.sites,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at h
  have g : |a n q.val|+|b q.val| ≤ (n:ℤ) := by
    unfold a b
    rw [abs_eq_max_neg,abs_eq_max_neg]
    omega
  unfold R V
  rw [abs_div,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← add_div,
    div_le_iff₀ (by positivity : 0 < (n:ℝ)),one_mul]
  exact_mod_cast g

lemma original_bill (u : Profile) (q : Site n e) :
    cost4 (CheckSquare.original u n e) e q.val.1 q.val.2 =
      u.bill (R n q.val) (V n q.val) := by
  obtain ⟨_,_,i,j⟩ := board_info q
  change u.A (((q.val.1:ℝ)+ -center n)/radius n)+u.A (((q.val.2:ℝ)+ -center n)/radius n)+
    u.D (((level e 2 q.val:ℝ)+shift n e 2)/radius n)+
    u.D (((level e 3 q.val:ℝ)+shift n e 3)/radius n) = _
  rw [i,j]
  unfold bill R V a b center radius
  push_cast
  congr 2 <;> ring

theorem outside_price (hu : u.Exact r) (hn : 1 ≤ n) (w : ℝ) (q : Site n e)
    (bad : ¬ keep u n q.val) (far : ¬ edges u n w q.val) :
    1+w/1000 ≤ cost4 (CheckSquare.original u n e) e q.val.1 q.val.2 := by
  rw [original_bill,bill_fold]
  by_contra! h
  obtain ⟨a,b,c⟩ := fold_diamond (point_inside hn q)
  exact (small_bill hu _ _ _ a b c h.le).elim bad (fun k => far (near_edges u _ k))

theorem price (hu : u.Exact r) (hn : 1 ≤ n) (q : Site n e) :
    1 ≤ cost4 (CheckSquare.original u n e) e q.val.1 q.val.2 := by
  rw [original_bill,bill_fold,le_div_iff₀ u.posTarget,one_mul]
  obtain ⟨a,b,_⟩ := fold_diamond (point_inside hn q)
  exact u.cover hu.bal _ _ a b

end
end ContactBoard
