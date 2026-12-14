import CashLift
import Problem
import Full

namespace Board.Cash
noncomputable section

theorem sum_add (f : ℕ → ℤ) (n : ℕ) :
    (add f n:ℝ) = ∑ i ∈ Finset.range n, (f i:ℝ) := by
  induction n with
  | zero => simp [add]
  | succ n ih => rw [add,Int.cast_add,ih,Finset.sum_range_succ]

variable {n : ℕ} {e : ℤ} {w : ℤ × ℤ → ℝ}
open Prellberg

theorem family (f : ℤ → ℤ → ℤ) (hf : ∀ z, 0 ≤ (f n z:ℝ))
    (nw : ∀ q ∈ cells n e, 0 ≤ w q)
    (b : ℤ) (g v : ℤ × ℤ → ℤ)
    (limit : ∀ k, (∑ q ∈ cells n e, if g q=k then w q else 0) ≤ 2)
    (idx : ∀ q ∈ cells n e, 1-(n:ℤ) ≤ v q ∧ v q ≤ (n:ℤ)-1 ∧ (v q+n-1)%2=b)
    (fiber : ∀ q z, v q = v z → g q = g z) :
    (∑ q ∈ cells n e, (f n (v q):ℝ)*w q) ≤ 2*(total f n b:ℝ) := by
  let I := fun q => ((v q+n-1)/2).toNat
  have mem (q : ℤ × ℤ) (hq : q ∈ cells n e) : I q ∈ Finset.range n := by
    rw [Finset.mem_range]
    obtain ⟨a,c,_⟩ := idx q hq
    unfold I
    omega
  have value (q : ℤ × ℤ) (hq : q ∈ cells n e) :
      v q = 2*(I q:ℤ)-n+1+b := by
    obtain ⟨a,_,c⟩ := idx q hq
    unfold I
    omega
  rw [← Finset.sum_fiberwise_of_maps_to mem (fun q => (f n (v q):ℝ)*w q),
    total, sum_add,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  let S := (cells n e).filter fun q => I q = i
  have cap : (∑ q ∈ S, w q) ≤ 2 := by
    rcases S.eq_empty_or_nonempty with hz|⟨z,hz⟩
    · simp [hz]
    obtain ⟨hz,iz⟩ := Finset.mem_filter.mp hz
    apply le_trans _ (limit (g z))
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro q hq
    by_cases eq : I q=i
    · have y := fiber q z (by rw [value q hq,value z hz,eq,iz])
      simp [eq,y]
    rw [if_neg eq]
    split <;> simp [nw q hq]
  rw [mul_comm (2:ℝ)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left cap (hf (2*(i:ℤ)-n+1+b)))
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨hq,iq⟩ := Finset.mem_filter.mp hq
  rw [value q hq,iq]

def coord (n x : ℤ) := 2*x-n+1

theorem charge (hn : 1 ≤ n) (q : ℤ × ℤ) (hq : q ∈ cells n e) :
    (threshold:ℝ)*n*n ≤
    (axis n (coord n q.1):ℝ)+(axis n (coord n q.2):ℝ)+
    (diagonal n (q.1+q.2-n+1):ℝ)+(diagonal n (q.1-q.2):ℝ) := by
  have pos : 0 < (n:ℤ) := by omega
  simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at hq
  obtain ⟨⟨⟨x₁,x₂⟩,⟨y₁,y₂⟩⟩,_⟩ := hq
  have h (v : ℤ) (a : 0 ≤ v) (b : v < n) :
      |(coord n v:ℝ)/((n:ℤ):ℝ)| ≤ 1 := by
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < ((n:ℤ):ℝ)),div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast (show |coord n v| ≤ (n:ℤ) by rw [abs_le]; unfold coord; omega)
  obtain ⟨x,z,hx,hz,_,t⟩ := sort_fees _ _ (h _ x₁ x₂) (h _ y₁ y₂)
  have cover : (threshold:ℝ)*((n:ℤ):ℝ)*((n:ℤ):ℝ) ≤ scale n * model.localTarget x z := by
    unfold Profile.localTarget
    split
    · exact (level n).1.le
    · exact (level n).2
  have b := cover.trans (mul_le_mul_of_nonneg_left (model.cover_two x z hx hz) (scale_pos pos).le)
  rw [← t model.priceP model.priceQ] at b
  have plus : (((q.1+q.2-n+1:ℤ):ℝ)/((n:ℤ):ℝ)) =
      ((coord n q.1:ℝ)/((n:ℤ):ℝ)+(coord n q.2:ℝ)/((n:ℤ):ℝ))/2 := by
    unfold coord
    push_cast
    ring
  have minus : (((q.1-q.2:ℤ):ℝ)/((n:ℤ):ℝ)) =
      ((coord n q.1:ℝ)/((n:ℤ):ℝ)-(coord n q.2:ℝ)/((n:ℤ):ℝ))/2 := by
    unfold coord
    push_cast
    ring
  rw [axis_eval _ pos,axis_eval _ pos,diagonal_eval _ pos,diagonal_eval _ pos,plus,minus]
  simpa only [Int.cast_natCast,expandFee,mul_add] using b

end
end Board.Cash
