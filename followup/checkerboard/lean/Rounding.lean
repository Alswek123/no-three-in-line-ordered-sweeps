import Tickets

/-! Correlated rounding. Two coordinates round with a common offset and
an offset of opposite sign. Each of the four projected prices is a
one-variable function. -/

open MeasureTheory intervalIntegral Set
namespace Board.Grid
noncomputable section

theorem fract_avg (F : ℝ → ℝ) (z : ℝ) :
    avg (fun v => F (Int.fract (z+v))) = ∫ t in (0:ℝ)..1, F t := by
  let G (x : ℝ) := F (Int.fract x)
  have hp : Function.Periodic G 1 := fun x => by unfold G; rw [Int.fract_add_one]
  change (∫ v in (-(1/2):ℝ)..1/2, G (z+v)) = _
  rw [integral_comp_add_left G,show z+1/2 = z+ -(1/2)+1 by ring,
    hp.intervalIntegral_add_eq _ 0,zero_add]
  apply intervalIntegral.integral_congr_ae
  have hn : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  filter_upwards [hn] with t ht
  rw [Set.uIoc_of_le zero_le_one]
  intro hx
  unfold G
  rw [Int.fract_eq_self.mpr ⟨hx.1.le,lt_of_le_of_ne hx.2 ht⟩]

theorem sum_near (r t v : ℝ) (e : ℤ) :
    near (r+v)+near (t-v)+e =
    near (r+t+e+(1/2-Int.fract (r+1/2+v))) := by
  unfold near Int.fract
  rw [show r+1/2+v = r+v+1/2 by ring]
  rw [show r+t+e+(1/2-(r+v+1/2-(⌊r+v+1/2⌋:ℝ)))+1/2 =
      (t-v+1/2)+(⌊r+v+1/2⌋:ℝ)+e by ring,
    Int.floor_add_intCast,Int.floor_add_intCast,add_comm (⌊r+v+1/2⌋ : ℤ)]

theorem diff_near (r t v : ℝ) :
    near (r+v)-near (t+v) = near (r-t+(Int.fract (t+1/2+v)-1/2)) := by
  unfold near Int.fract
  rw [show t+1/2+v=t+v+1/2 by ring]
  rw [show r-t+(t+v+1/2-(⌊t+v+1/2⌋:ℝ)-1/2)+1/2 =
      (r+v+1/2)-(⌊t+v+1/2⌋:ℝ) by ring,Int.floor_sub_intCast]

theorem avg_sum (T : Ticket) (r t : ℝ) (e : ℤ) :
    avg (fun v => T.fee (near (r+v)+near (t-v)+e)) =
      smooth 1 T.step (r+t+e) := by
  let F := fun x => T.step (r+t+e+x)
  simp_rw [sum_near]
  change avg (fun v => F (1/2-Int.fract (r+1/2+v))) = _
  rw [fract_avg (fun x => F (1/2-x)),integral_comp_sub_left F]
  unfold smooth avg
  simp_rw [one_mul]
  rw [show (1/2:ℝ)-1= -(1/2) by ring,sub_zero]

theorem avg_diff (T : Ticket) (r t : ℝ) :
    avg (fun v => T.fee (near (r+v)-near (t+v))) = smooth 1 T.step (r-t) := by
  let F := fun x => T.step (r-t+x)
  simp_rw [diff_near]
  change avg (fun v => F (Int.fract (t+1/2+v)-1/2)) = _
  rw [fract_avg (fun x => F (x-1/2)),integral_comp_sub_right F]
  unfold smooth avg
  simp_rw [one_mul]
  rw [show (1:ℝ)-1/2=1/2 by ring,zero_sub]

def fstR (r u v : ℝ) := near (r+u+v)
def sndR (t u v : ℝ) := near (t+u-v)
def rowR (r t : ℝ) (e : ℤ) (u v : ℝ) := fstR r u v+sndR t u v+e
def colR (r t u v : ℝ) := fstR r u v-sndR t u v

def dbl (F : ℝ → ℝ → ℝ) := avg fun u => avg (F u)

theorem row_avg (T : Ticket) (r t : ℝ) (e : ℤ) :
    dbl (fun u v => T.fee (rowR r t e u v)) = T.price 2 (r+t+e) := by
  unfold dbl rowR fstR sndR Ticket.price
  simp_rw [avg_sum]
  unfold smooth
  congr 1
  ext u
  rw [show r+u+(t+u)+e=r+t+e+2*u by ring]

theorem col_avg (T : Ticket) (r t : ℝ) :
    dbl (fun u v => T.fee (colR r t u v)) = T.price 2 (r-t) := by
  have swap : dbl (fun u v => T.fee (colR r t u v)) =
      dbl (fun v u => T.fee (colR r t u v)) := by
    unfold dbl avg
    simp_rw [intervalIntegral.integral_of_le order]
    apply integral_integral_swap
    have hi : Measurable (fun p : ℝ × ℝ => T.fee (colR r t p.1 p.2)) := by
      apply (measurable_of_countable T.fee).comp
        (g:=T.fee) (f:=fun p : ℝ × ℝ => colR r t p.1 p.2)
      unfold colR fstR sndR near
      fun_prop
    apply (integrable_const T.total).mono' hi.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (T.nn _)]
      exact T.bound _
  rw [swap]
  unfold dbl colR fstR sndR Ticket.price
  simp_rw [show ∀ u v : ℝ, r+u+v=r+v+u by intros; ring,
    show ∀ u v : ℝ, t+u-v=t-v+u by intros; ring, avg_diff]
  unfold smooth
  congr 1
  ext v
  rw [show r+v-(t-v)=r-t+2*v by ring]

theorem fst_avg (T : Ticket) (r : ℝ) :
    dbl (fun u v => T.fee (fstR r u v)) = T.price 1 r := by
  unfold dbl fstR Ticket.price smooth Ticket.step
  simp_rw [one_mul]

theorem snd_avg (T : Ticket) (t : ℝ) :
    dbl (fun u v => T.fee (sndR t u v)) = T.price 1 t := by
  unfold dbl sndR Ticket.price smooth Ticket.step
  simp_rw [one_mul,sub_eq_add_neg]
  congr 1
  ext u
  exact avg_flip (fun v => T.fee (near (t+u+v)))

end
end Board.Grid
