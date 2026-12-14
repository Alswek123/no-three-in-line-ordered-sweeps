import PriceSums
open MeasureTheory intervalIntegral Set
namespace Board.Grid
noncomputable section

theorem int_pair {F : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry F)) :
    Integrable (Function.uncurry F) pairLaw := by
  unfold pairLaw
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem dbl_line (A B C D : ℝ → ℝ) (x y : ℝ)
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C) (hd : Continuous D)
    (h : ∀ u ∈ basic, ∀ v ∈ basic,
      1 ≤ A (x+u+v)+B (y+u-v)+C ((x+y)/2+u)+D ((x-y)/2+v)) :
    1 ≤ mean (mean A) x + mean (mean B) y + mean C ((x+y)/2) + mean D ((x-y)/2) := by
  have h₁ : dbl (fun u v => B (y+u-v)) = mean (mean B) y := by
    unfold dbl mean
    congr 1
    ext u
    simp_rw [sub_eq_add_neg]
    exact avg_flip (fun v => B (y+u+v))
  have h₂ : dbl (fun u _ => C ((x+y)/2+u)) = mean C ((x+y)/2) := by
    simp [dbl,mean]
  have h₃ : dbl (fun _ v => D ((x-y)/2+v)) = mean D ((x-y)/2) := by
    simp [dbl,mean]
  rw [← h₁,← h₂,← h₃]
  apply dbl_cover (fun u v => A (x+u+v)) _ _ _ _ _ _ _ h <;>
    apply int_pair <;> unfold Function.uncurry <;> fun_prop

theorem sample_cover {A B C D : ℝ → ℝ} (ha : ValidPrice A) (hb : ValidPrice B)
    (hc : ValidPrice C) (hd : ValidPrice D) (h : SquareCover A B C D)
    {s x y : ℝ} (hs : 0 < s)
    (hx : -s ≤ x-1 ∧ x+1 ≤ s) (hy : -s ≤ y-1 ∧ y+1 ≤ s) :
    1 ≤ mean (mean (cut A s)) x + mean (mean (cut B s)) y +
      mean (cut C s) ((x+y)/2) + mean (cut D s) ((x-y)/2) := by
  apply dbl_line _ _ _ _ _ _ (cut_cont ha s) (cut_cont hb s) (cut_cont hc s) (cut_cont hd s)
  intro u hu v hv
  obtain ⟨a,b⟩ := hu
  obtain ⟨c,d⟩ := hv
  have rx : |(x+u+v)/s| ≤ 1 := by
    rw [abs_le,le_div_iff₀ hs,div_le_iff₀ hs]
    constructor <;> linarith [hx.1,hx.2]
  have ry : |(y+u-v)/s| ≤ 1 := by
    rw [abs_le,le_div_iff₀ hs,div_le_iff₀ hs]
    constructor <;> linarith [hy.1,hy.2]
  have cost := h _ _ rx ry
  rw [show ((x+u+v)/s+(y+u-v)/s)/2=((x+y)/2+u)/s by ring,
      show ((x+u+v)/s-(y+u-v)/s)/2=((x-y)/2+v)/s by ring] at cost
  unfold cut
  exact cost.trans (add_le_add (add_le_add (add_le_add (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _))

def outer (n : ℕ) := ((n:ℝ)+1)/2
theorem outer_pos (n : ℕ) : 0 < outer n := by unfold outer; positivity

def shift (n : ℕ) (e : ℤ) (r : Fin 4) : ℝ :=
  if r=0 then -center n else if r=1 then -center n else
    if r=2 then (e:ℝ)/2-center n else (e:ℝ)/2

theorem board_info {n : ℕ} {e : ℤ} (q : Site n e) :
    let x := (q.val.1:ℝ)-center n
    let y := (q.val.2:ℝ)-center n
    (-outer n ≤ x-1 ∧ x+1 ≤ outer n) ∧
    (-outer n ≤ y-1 ∧ y+1 ≤ outer n) ∧
    (level e 2 q:ℝ)+shift n e 2 = (x+y)/2 ∧
    (level e 3 q:ℝ)+shift n e 3 = (x-y)/2 := by
  obtain ⟨⟨x,y⟩,hq⟩ := q
  obtain ⟨⟨a,b⟩,⟨c,d⟩,t⟩ := (on_board x y).mp hq
  have x₀ : (0:ℝ) ≤ x := by exact_mod_cast a
  have y₀ : (0:ℝ) ≤ y := by exact_mod_cast c
  have x₁ : (x:ℝ)+1 ≤ n := by exact_mod_cast (show x+1 ≤ (n:ℤ) by omega)
  have y₁ : (y:ℝ)+1 ≤ n := by exact_mod_cast (show y+1 ≤ (n:ℤ) by omega)
  have d₁ : 2*((((x+y-e)/2:ℤ)):ℝ) = (x:ℝ)+y-e := by
    exact_mod_cast (show 2*((x+y-e)/2) = x+y-e by omega)
  have d₂ : 2*((((x-y-e)/2:ℤ)):ℝ) = (x:ℝ)-y-e := by
    exact_mod_cast (show 2*((x-y-e)/2) = x-y-e by omega)
  dsimp [level,shift,outer,center]
  norm_num
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith

end
end Board.Grid
