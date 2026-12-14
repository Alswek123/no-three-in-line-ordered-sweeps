import Sampling
import Full

open MeasureTheory intervalIntegral
namespace Board.Grid
noncomputable section

def Ticket.lift (T : Ticket) (c s b t : ℝ) := T.price c (s*t+b)

theorem Ticket.lift_valid (T : Ticket) {c : ℝ} (hc : c ≠ 0) (s b : ℝ) :
    ValidPrice (T.lift c s b) :=
  ⟨(T.price_cont hc).comp (show Continuous (fun t : ℝ => s*t+b) by fun_prop),
    fun _ _ => (T.price_band hc).nn _⟩

theorem Ticket.lift_cost (T : Ticket) {c s : ℝ} (hc : c ≠ 0) (hs : 0 < s) (b : ℝ) :
    s*toll (T.lift c s b) ≤ T.total := by
  unfold toll Ticket.lift
  rw [integral_comp_mul_add _ hs.ne', smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  exact (T.price_band hc).cost _ _ (by linarith)

def center (n : ℕ) := ((n:ℝ)-1)/2
def inner (n : ℕ) := ((n:ℝ)-3)/2

variable {n : ℕ} {e : ℤ} {p : Fin 4 → ℤ → ℝ}

theorem inner_pos (hn : 4 ≤ n) : 0 < inner n := by
  have a : (4:ℝ) ≤ n := by exact_mod_cast hn
  unfold inner
  linarith

theorem inner_range (hn : 4 ≤ n) {u : ℝ} (hu : |u| ≤ 1) :
    1 ≤ inner n*u+center n ∧ inner n*u+center n ≤ (n:ℝ)-2 := by
  obtain ⟨l,r⟩ := abs_le.mp hu
  have h₁ := mul_le_mul_of_nonneg_left l (inner_pos hn).le
  have h₂ := mul_le_mul_of_nonneg_left r (inner_pos hn).le
  unfold center inner at *
  constructor <;> linarith

theorem lift_cover (hn : 4 ≤ n) (h : GridCover n e p) :
    SquareCover ((ticket h 0).lift 2 (inner n) (center n))
      ((ticket h 1).lift 2 (inner n) (center n))
      ((ticket h 2).lift 1 (inner n) (center n-e/2))
      ((ticket h 3).lift 1 (inner n) (-(e:ℝ)/2)) := by
  intro u v hu hv
  let r := inner n*((u+v)/2)+(center n-e/2)
  let t := inner n*((u-v)/2)+(-(e:ℝ)/2)
  have i : r+t+e=inner n*u+center n := by unfold r t; ring
  have j : r-t=inner n*v+center n := by unfold r t; ring
  have a := inner_range hn hu
  have b := inner_range hn hv
  have hl := ticket_dbl h r t (by rw [i]; exact a.1) (by rw [i]; exact a.2)
    (by rw [j]; exact b.1) (by rw [j]; exact b.2)
  rw [i,j] at hl
  exact hl

theorem lower_bill (r : Root) (hn : 4 ≤ n) (h : GridCover n e p) :
    ((n:ℝ)-3)*alpha r ≤ invoice n e p := by
  have ha : (2:ℝ) ≠ 0 := by norm_num
  have hs := inner_pos hn
  have b := mul_le_mul_of_nonneg_left
    (square_lower r ((ticket h 0).lift_valid ha _ _) ((ticket h 1).lift_valid ha _ _)
      ((ticket h 2).lift_valid one_ne_zero _ _) ((ticket h 3).lift_valid one_ne_zero _ _)
      (lift_cover hn h)) hs.le
  rw [invoice,Fin.sum_univ_four,← ticket_cost h,← ticket_cost h,← ticket_cost h,← ticket_cost h]
  rw [show (n:ℝ)-3=2*inner n by unfold inner; ring]
  linarith only [b,(ticket h 0).lift_cost ha hs (center n),
    (ticket h 1).lift_cost ha hs (center n),
    (ticket h 2).lift_cost one_ne_zero hs (center n-e/2),
    (ticket h 3).lift_cost one_ne_zero hs (-(e:ℝ)/2)]

#print axioms Board.Grid.lower_bill
end
end Board.Grid
