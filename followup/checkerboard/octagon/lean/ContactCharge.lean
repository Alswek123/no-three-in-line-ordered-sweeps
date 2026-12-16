import ContactSite

namespace ContactBoard
open Board Board.Profile Board.Grid Prellberg Prellberg.Conic
noncomputable section
open scoped Classical

variable {n : ℕ} {e : ℤ} {u : Profile} {r : Root} {S : Finset Point}

theorem same {v : Profile} (hu : u.Exact r) (hv : v.Exact r) : u=v := by
  have p := hu.hp.trans hv.hp.symm
  have h := hu.hh.trans hv.hh.symm
  have g := hu.hg.trans hv.hg.symm
  have l := hu.hl.trans hv.hl.symm
  cases u
  cases v
  simp only at p h g l
  simp only [p,h,g,l]

def expensive (u : Profile) (n : ℕ) (w : ℝ) (q : Point) :=
  ¬keep u n q ∧ ¬edges u n w q

theorem debit (hu : u.Exact r) (hn : 1 ≤ n) (he : e=0 ∨ e=1)
    (sub : S ⊆ cells n e) (hs : noThree S) (w : ℝ) :
    (S.card:ℝ) + count S (expensive u n w)*(w/1000) ≤
      (n:ℝ)*alpha r + 17/(10*n) := by
  obtain ⟨v,hv,hp⟩ := CheckSquare.original_cost r hn e
  rw [same hv hu] at hp
  let mass : Point → ℝ := fun z => if z ∈ S then 1 else 0
  let f : Point → ℝ := fun z => 1+(if expensive u n w z then w/1000 else 0)
  have h : Pack (n:=n) (e:=e) (fun q => mass q.val) :=
    (unscaled he mass _ (fun _ => rfl)).mp (indicator_feasible sub hs).1
  have p (q : Site n e) :
      f q.val ≤ cost4 (CheckSquare.original u n e) e q.val.1 q.val.2 := by
    unfold f
    split
    · rename_i g
      exact outside_price hu hn w q g.1 g.2
    rw [add_zero]
    exact price hu hn q
  have a := pay_bound (CheckSquare.original_nn u n e) h (f:=fun q => f q.val) p
  have sm : ∑ q : Site n e, f q.val*mass q.val =
      (S.card:ℝ) + count S (expensive u n w)*(w/1000) := by
    rw [Finset.sum_coe_sort (Board.Grid.sites n e) (fun q => f q*mass q),← cells_eq _ he]
    have d := Finset.sum_subset (f:=fun q => f q*mass q) sub (by intro q _ hh; simp [mass,hh])
    rw [← d]
    calc
      _ = ∑ q ∈ S, f q := Finset.sum_congr rfl (fun q hq => by simp [mass,hq])
      _ = _ := by simp [f,count,Finset.sum_add_distrib,← Finset.sum_filter]
  rw [sm] at a
  exact a.trans hp

def core (u : Profile) (n : ℕ) (s : ℝ) (q : Point) :=
  keep u n q ∧ ¬edges u n s q

lemma wide {s w : ℝ} (h : s ≤ w) (q : Point) (a : edges u n s q) :
    edges u n w q := by
  unfold edges nearD nearA close at a ⊢
  rcases a with (a|a|a)|(a|a|a)|(a|a|a)|(a|a|a) <;>
    (have := a.trans h; tauto)

theorem charge (hu : u.Exact r) (hn : 1 ≤ n) (he : e=0 ∨ e=1)
    (sub : S ⊆ cells n e) (hs : noThree S) {s w : ℝ} (hs0 : 0 ≤ s) (hw : 0 ≤ w) :
    ((S.card:ℝ)-count S (core u n s)-96*n*s-48-96*n*w)*w ≤
      1000*((n:ℝ)*alpha r + 17/(10*n) - S.card) := by
  let C := core u n s
  let E := edges u n (s+w)
  let P := expensive u n w
  have a : (S.card:ℝ) ≤ count S C + (count S E + count S P) := by
    have f : count S (fun _ => True) = (S.card:ℝ) := by simp [count]
    refine f.ge.trans ((count_le (Q:=fun z => C z ∨ E z ∨ P z) ?_).trans
      ((count_or S C (fun z => E z ∨ P z)).trans (add_le_add le_rfl (count_or S E P))))
    intro z _ _
    by_cases h : E z
    · exact .inr (.inl h)
    by_cases k : keep u n z
    · exact .inl ⟨k,fun e => h (wide (by linarith : s ≤ s+w) z e)⟩
    exact .inr (.inr ⟨k,fun e => h (wide (by linarith : w ≤ s+w) z e)⟩)
  have b : count S E ≤ 96*n*(s+w)+48 := edges_count u hs hn (add_nonneg hs0 hw)
  have t : (S.card:ℝ)-count S C-96*n*s-48-96*n*w ≤ count S P := by linarith only [a,b]
  refine le_trans (mul_le_mul_of_nonneg_right t hw) ?_
  unfold P
  linarith only [debit hu hn he sub hs w]
end
end ContactBoard
