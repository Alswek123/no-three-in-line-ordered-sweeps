import GridSites

open MeasureTheory intervalIntegral Set
namespace Board.Grid
noncomputable section

abbrev pairLaw : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ).restrict basic).prod ((volume : Measure ℝ).restrict basic)

instance basic_finite : IsFiniteMeasure ((volume : Measure ℝ).restrict basic) := by
  unfold basic; infer_instance

theorem dbl_int (F : ℝ → ℝ → ℝ) (hf : Integrable (Function.uncurry F) pairLaw) :
    dbl F = ∫ p, F p.1 p.2 ∂pairLaw := by
  have eq : (volume : Measure ℝ).restrict (Ioc (-(1/2)) (1/2)) = volume.restrict basic :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  unfold dbl avg
  simp_rw [intervalIntegral.integral_of_le order,eq]
  exact integral_integral hf

theorem dbl_charge (T : Ticket) (f : ℝ → ℝ → ℤ) (hf : Measurable (Function.uncurry f)) :
    Integrable (Function.uncurry (fun u v => T.fee (f u v))) pairLaw := by
  apply (integrable_const T.total).mono'
    ((measurable_of_countable T.fee).comp hf).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun p => by
    simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (T.nn _)]
    exact T.bound _

theorem dbl_cover (A B C D : ℝ → ℝ → ℝ)
    (ha : Integrable (Function.uncurry A) pairLaw)
    (hb : Integrable (Function.uncurry B) pairLaw)
    (hc : Integrable (Function.uncurry C) pairLaw)
    (hd : Integrable (Function.uncurry D) pairLaw)
    (h : ∀ u ∈ basic, ∀ v ∈ basic, 1 ≤ A u v+B u v+C u v+D u v) :
    1 ≤ dbl A + dbl B + dbl C + dbl D := by
  have one : (1:ℝ) = ∫ _p : ℝ × ℝ, (1:ℝ) ∂pairLaw := by
    rw [← dbl_int (fun _ _ => (1:ℝ)) (integrable_const _)]
    simp [dbl]
  rw [one,dbl_int _ ha,dbl_int _ hb,dbl_int _ hc,dbl_int _ hd]
  unfold Function.uncurry at ha hb hc hd
  have hab : Integrable (fun p : ℝ × ℝ => A p.1 p.2+B p.1 p.2) pairLaw := ha.add hb
  have habc : Integrable (fun p : ℝ × ℝ => A p.1 p.2+B p.1 p.2+C p.1 p.2) pairLaw := hab.add hc
  rw [← integral_add ha hb,← integral_add hab hc,← integral_add habc hd]
  apply integral_mono_ae (integrable_const _) (((ha.add hb).add hc).add hd)
  unfold pairLaw
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  exact h p.1 hp.1 p.2 hp.2

variable {n : ℕ} {e : ℤ} {p : Fin 4 → ℤ → ℝ}

def ticket (h : GridCover n e p) (r : Fin 4) : Ticket where
  levels := levels n e r
  fee k := if k ∈ levels n e r then p r k else 0
  nn k := by split; exact h.1 r k; exact le_rfl
  off k hk := if_neg hk

theorem ticket_cost (h : GridCover n e p) (r : Fin 4) :
    (ticket h r).total = ∑ k ∈ levels n e r, p r k := by
  apply Finset.sum_congr rfl
  intro k hk
  exact if_pos hk

theorem ticket_site (h : GridCover n e p) (q : Site n e) :
    1 ≤ cost4 (fun r => (ticket h r).fee) e q.val.1 q.val.2 := by
  have eq (r : Fin 4) : (ticket h r).fee (level e r q) = p r (level e r q) :=
    if_pos (belongs q r)
  have he := h.2 q
  rw [← cost_sum _ _ q.val] at he ⊢
  simp_rw [eq]
  exact he

theorem ticket_dbl (h : GridCover n e p) (r t : ℝ)
    (lo : 1 ≤ r+t+e) (hi : r+t+e ≤ (n:ℝ)-2)
    (lo' : 1 ≤ r-t) (hi' : r-t ≤ (n:ℝ)-2) :
    1 ≤ (ticket h 0).price 2 (r+t+e)+(ticket h 1).price 2 (r-t)+
      (ticket h 2).price 1 r + (ticket h 3).price 1 t := by
  rw [← row_avg,← col_avg,← fst_avg,← snd_avg]
  apply dbl_cover
  · apply dbl_charge
    unfold Function.uncurry rowR fstR sndR near
    fun_prop
  · apply dbl_charge
    unfold Function.uncurry colR fstR sndR near
    fun_prop
  · apply dbl_charge
    unfold Function.uncurry fstR near
    fun_prop
  · apply dbl_charge
    unfold Function.uncurry sndR near
    fun_prop
  intro u hu v hv
  have he := ticket_site h ⟨_,rnd_site e r t lo hi lo' hi' hu hv⟩
  dsimp only at he
  rw [cost_round] at he
  exact he

end
end Board.Grid
