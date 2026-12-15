import Ordinary
import Queens
import FourFive
namespace Rectangle
open Finset Prellberg Board
noncomputable section

variable {q p r : ℕ} {e : ℤ} {S : Finset Pt}

private lemma upper5 (o : Root) (he : e=0 ∨ e=1) (s : inside 5 5 e S)
    (k : lines S) : S.card ≤ 7 ∨ (e=1 ∧ S.card=8) := by
  by_cases t : e=1
  · subst e
    have a := five_cap s k
    omega
  have a := square_gap (q:=5) o (by decide) (by decide) he (by simp [t]) s k
  have m : (S.card:ℝ) < 8 := by
    push_cast at a
    linarith only [a,(alpha_range o).2,loss_pos 5]
  have : S.card < 8 := by exact_mod_cast m
  omega

private lemma side5 (o : Root) (he : e=0 ∨ e=1)
    (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) (s : inside (5+u) (5+v) e S)
    (k : lines S) :
    S.card ≤ 7+u+v ∨ (5+u=5 ∧ 5+v=5 ∧ e=1 ∧ S.card=8) := by
  interval_cases u <;> interval_cases v
  · have := upper5 o he s k
    omega
  · have a := long_gap (q:=5) o s k
    have m : (S.card:ℝ) < 9 := by
      push_cast at a
      linarith only [a,(alpha_range o).2,loss_pos 5]
    have : S.card < 9 := by exact_mod_cast m
    omega
  · have a := short_gap (q:=5) o s k
    have m : (S.card:ℝ) < 9 := by
      push_cast at a
      linarith only [a,(alpha_range o).2,loss_pos 5]
    have : S.card < 9 := by exact_mod_cast m
    omega
  · have a := square_gap (q:=6) (u:=6) o (by decide) (by decide) he (by omega) s k
    have m : (S.card:ℝ) < 10 := by
      push_cast at a
      linarith only [a,(alpha_range o).2,loss_pos 6]
    have : S.card < 10 := by exact_mod_cast m
    omega

private lemma side4 (o : Root) (he : e=0 ∨ e=1)
    (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) (s : inside (4+u) (4+v) e S)
    (k : lines S) :
    2*S.card ≤ 12+u+v ∨ (4+u=5 ∧ 4+v=5 ∧ e=1 ∧ S.card=8) := by
  interval_cases u <;> interval_cases v
  · have a := square_gap (q:=4) (u:=4) o (by decide) (by decide) he (by omega) s k
    have m : (S.card:ℝ) < 7 := by
      push_cast at a
      linarith only [a,(alpha_range o).2,loss_pos 4]
    have : S.card < 7 := by exact_mod_cast m
    omega
  · have := four_by_five he s k
    omega
  · have a := four_by_five he s.flip k.flip
    rw [flip_card] at a
    omega
  · have := upper5 o he s k
    omega

lemma Setup.corrected (h : Setup q p r e S)
    {a c : ℝ} (aq : (q:ℝ)+1 ≤ a) (ac : c ≤ a) (hc : 0 ≤ c)
    (k : ∀ b ∈ blocks p S, wt p S b - (if b ∈ exceptional q p r e S then 1 else 0)
        ≤ a+c*((extra r b.1:ℝ)+extra r b.2)) :
    (S.card:ℝ) ≤ ((blocks p S).card:ℝ)*a+2*c*r+(exceptional q p r e S).card := by
  let z := fun b => wt p S b - (if b ∈ exceptional q p r e S then 1 else 0)
  have hl (b : Pt) (_ : b ∈ blocks p S) : z b ≤ wt p S b := by
    apply sub_le_self
    split <;> norm_num
  have t := two_axes h.small.le aq ac hc (h.stripes.1.mono hl) (h.stripes.2.mono hl) k
  have f : (blocks p S).filter (fun b => b ∈ exceptional q p r e S) = exceptional q p r e S := by
    ext b
    simp only [mem_filter,exceptional]
    tauto
  unfold z at t
  rw [sum_sub_distrib,total_wt,sum_boole,f] at t
  exact sub_le_iff_le_add.mp t

lemma Setup.region (h : Setup q p r e S) (o : Root) (d n : ℕ)
    (g : ∀ i ∈ Ico (0:ℤ) p, q+extra r i=5 → (d:ℤ) ≤ i ∧ i < (d:ℤ)+n) :
    ((exceptional q p r e S).card:ℝ) ≤ 0.79*((n:ℝ)+1) := by
  let j := (e-1)%2
  have sub : (exceptional q p r e S).image (shift d) ⊆ cells n j := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    obtain ⟨m,x,y,t,_⟩ := mem_filter.mp ha
    have i := g _ (h.block_mem m).1 x
    have u := g _ (h.block_mem m).2 y
    unfold shade at t
    simp only [cells,mem_filter,mem_product,mem_Ico,j,shift]
    omega
  have a := (h.queens.shifted d).bound o (by unfold j; omega) sub
  rwa [shift_card] at a

lemma Setup.four (h : Setup 4 p r e S) (o : Root) :
    (S.card:ℝ) ≤ ((blocks p S).card:ℝ)*6+1.79*r+0.79 := by
  have a := h.region o 0 r (by
    intro i hi l
    rw [mem_Ico] at hi
    unfold extra at l
    split at l <;> omega)
  have m : (S.card:ℝ) ≤ ((blocks p S).card:ℝ)*6+2*(1/2)*r+(exceptional 4 p r e S).card := by
    apply h.corrected (by norm_num) (by norm_num) (by norm_num)
    intro b hb
    have t := side4 o (side01 b e) _ _ (extra01 _ _) (extra01 _ _) (h.fit b) (inherited _ b h.cap)
    rw [local_card] at t
    unfold wt
    rcases t with t|t
    · have u : 2*((fibre p S b).card:ℝ) ≤ 12+(extra r b.1:ℝ)+extra r b.2 := by exact_mod_cast t
      split <;> linarith
    · have i : b ∈ exceptional 4 p r e S := mem_filter.mpr ⟨hb,t⟩
      have x : extra r b.1 = 1 := by omega
      have y : extra r b.2 = 1 := by omega
      rw [if_pos i,x,y,t.2.2.2]
      norm_num
  linarith only [a,m]

lemma Setup.five (h : Setup 5 p r e S) (o : Root) :
    (S.card:ℝ) ≤ ((blocks p S).card:ℝ)*7+0.79*p+1.21*r+0.79 := by
  have hr := h.small
  have a := h.region o r (p-r) (by
    intro i hi l
    rw [mem_Ico] at hi
    unfold extra at l
    split at l <;> omega)
  rw [Nat.cast_sub hr.le] at a
  have m : (S.card:ℝ) ≤ ((blocks p S).card:ℝ)*7+2*1*r+(exceptional 5 p r e S).card := by
    apply h.corrected (by norm_num) (by norm_num) (by norm_num)
    intro b hb
    have t := side5 o (side01 b e) _ _ (extra01 _ _) (extra01 _ _) (h.fit b) (inherited _ b h.cap)
    rw [local_card] at t
    unfold wt
    rcases t with t|t
    · have u : ((fibre p S b).card:ℝ) ≤ 7+(extra r b.1:ℝ)+extra r b.2 := by exact_mod_cast t
      split <;> linarith
    · have i : b ∈ exceptional 5 p r e S := mem_filter.mpr ⟨hb,t⟩
      have x : extra r b.1 = 0 := by omega
      have y : extra r b.2 = 0 := by omega
      rw [if_pos i,x,y,t.2.2.2]
      norm_num
  linarith only [a,m]

#print axioms Setup.four
#print axioms Setup.five
end
end Rectangle
