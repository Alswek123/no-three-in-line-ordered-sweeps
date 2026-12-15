import ResidueBox

namespace Rectangle
open Prellberg Board Finset
noncomputable section

variable {q u v : ℕ} {e : ℤ} {S : Finset Pt}

lemma inside.flip (h : inside u v e S) : inside v u e (S.image Prod.swap) := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  have r := h _ ha
  simp only [Prod.fst_swap,Prod.snd_swap]
  omega

lemma lines.flip (h : lines S) : lines (S.image Prod.swap) := by
  refine ⟨transfer (Subset.refl S) h.2.1 ?_,transfer (Subset.refl S) h.1 ?_,
    transfer (Subset.refl S) h.2.2.1 ?_,transfer (Subset.refl S) h.2.2.2 ?_⟩
  · exact fun _ _ _ _ e => e
  · exact fun _ _ _ _ e => e
  · intro a ha b hb eq
    simp only [plus,Prod.fst_swap,Prod.snd_swap] at *
    omega
  · intro a ha b hb eq
    simp only [minus,Prod.fst_swap,Prod.snd_swap] at *
    omega

lemma flip_card (S : Finset Pt) : (S.image Prod.swap).card=S.card :=
  card_image_of_injective _ (fun _ _ h => by simpa using congrArg Prod.swap h)

lemma inside.square (h : inside q q e S) : S ⊆ cells q e := by
  intro a ha
  simp only [cells,mem_filter,mem_product,mem_Ico]
  have := h a ha
  tauto

lemma inside.to_box (h : inside q (q+1) e S) : box q e S := by
  intro b hb
  have := h b hb
  omega

lemma side01 (b : Pt) (e : ℤ) : shade e b = 0 ∨ shade e b = 1 := by
  unfold shade
  omega

def loss (q : ℕ) : ℝ := 1/(6000*Real.sqrt (2*(q:ℝ)+2))

lemma loss_le (q : ℕ) : loss q ≤ 1/6000 := by
  have h : 1 ≤ Real.sqrt (2*(q:ℝ)+2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [show (0:ℝ) ≤ q by positivity])
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma loss_pos (q : ℕ) : 0 < loss q := by unfold loss; positivity

lemma square_gap (r : Root) (hu : 1 ≤ u) (w : u ≤ q+1)
    (he : e=0 ∨ e=1) (ex : ¬(u=5 ∧ e=1))
    (h : inside u u e S) (k : lines S) :
    (S.card:ℝ) < u*alpha r-loss q := by
  have a := gap_four (r:=r) hu he ex h.square (indicator h.square k)
  have le : (u:ℝ) ≤ 2*(q:ℝ)+2 := by exact_mod_cast (show u ≤ 2*q+2 by omega)
  have c : 1/(6000*Real.sqrt (2*(q:ℝ)+2)) ≤ 1/(3000*Real.sqrt (u:ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (by
      linarith [Real.sqrt_le_sqrt le,Real.sqrt_nonneg (u:ℝ)])
  exact lt_of_lt_of_le a (sub_le_sub_left c _)

lemma long_gap (r : Root) (h : inside q (q+1) e S) (k : lines S) :
    (S.card:ℝ) < ((q:ℝ)+1/2)*alpha r-loss q := by
  have a := strict_double r h.to_box k
  have c : loss q ≤ 1/(6000*Real.sqrt (2*(q:ℝ)+1)) :=
    one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by norm_num))
  have d : 1/(3000*Real.sqrt (2*(q:ℝ)+1)) =
      2*(1/(6000*Real.sqrt (2*(q:ℝ)+1))) := by ring
  rw [d] at a
  linarith only [a,c]

lemma short_gap (r : Root) (h : inside (q+1) q e S) (k : lines S) :
    (S.card:ℝ) < ((q:ℝ)+1/2)*alpha r-loss q := by
  have a := long_gap r h.flip k.flip
  rwa [flip_card] at a

lemma mixed_gap (r : Root) (hq : 1 ≤ q) (he : e=0 ∨ e=1)
    (ex : ¬(q=4 ∨ q=5)) (hu : u ≤ 1) (hv : v ≤ 1)
    (h : inside (q+u) (q+v) e S) (k : lines S) :
    (S.card:ℝ) ≤ (q:ℝ)*alpha r-loss q+alpha r/2*((u:ℝ)+v) := by
  interval_cases u <;> interval_cases v
  · simp only [add_zero] at h
    have t := square_gap (q:=q) r hq (by omega) he (by omega) h k
    simpa using t.le
  · simp only [add_zero] at h
    push_cast
    linarith only [long_gap r h k]
  · simp only [add_zero] at h
    push_cast
    linarith only [short_gap r h k]
  · have t := square_gap (q:=q) r (by omega) le_rfl he (by omega) h k
    push_cast at t ⊢
    linarith only [t]

#print axioms mixed_gap
end
end Rectangle
