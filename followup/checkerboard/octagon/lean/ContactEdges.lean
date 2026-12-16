import ContactGrid
namespace ContactBoard
open Board Board.Profile Prellberg.Conic
noncomputable section

variable {n : ℕ} {S : Finset Point} {w : ℝ}

def edges (u : Profile) (n : ℕ) (w : ℝ) (q : Point) :=
  nearD u w (face n (a n q)) ∨ nearD u w (face n (b q)) ∨
    nearA u w (face n (x n q)) ∨ nearA u w (face n (y n q))

theorem near_edges (u : Profile) (q : Point)
    (h : near u w (first (R n q) (V n q)) (last (R n q) (V n q))) :
    edges u n w q := by
  have e := diagonal_pair n q
  have g := axes_pair n q
  dsimp only at e g
  unfold edges
  rcases h with ha|hb|hc|hd
  · rcases e with h|h <;> rw [h.1] at ha <;> tauto
  · rcases e with h|h <;> rw [h.2] at hb <;> tauto
  · rcases g with h|h <;> rw [h.1] at hc <;> tauto
  rcases g with h|h <;> rw [h.2] at hd <;> tauto

theorem close_count (hs : noThree S) {f : Point → ℤ} (hf : straight f)
    (hn : 1 ≤ n) (hw : 0 ≤ w) (l c r : ℝ) :
    count S (fun z => close (face n (f z)) l c r w) ≤ 24*n*w+12 := by
  let P := fun t : ℝ => fun z => |face n (f z)-t| ≤ w
  refine (count_or S (P l) (fun q => P c q ∨ P r q)).trans ?_
  have h (t : ℝ) : count S (P t) ≤ 8*n*w+4 := strip_count hs hf hn hw t
  linarith only [h l,h c,h r,count_or S (P c) (P r)]

theorem edges_count (u : Profile) (hs : noThree S) (hn : 1 ≤ n) (hw : 0 ≤ w) :
    count S (edges u n w) ≤ 96*n*w+48 := by
  let i := fun q => nearD u w (face n (a n q))
  let j := fun q => nearD u w (face n (b q))
  let k := fun q => nearA u w (face n (x n q))
  let l := fun q => nearA u w (face n (y n q))
  obtain ⟨ha,hb,hx,hy⟩ := four n
  have a1 : count S i ≤ 24*n*w+12 := close_count hs ha hn hw u.p u.c u.d
  have a2 : count S j ≤ 24*n*w+12 := close_count hs hb hn hw u.p u.c u.d
  have a3 : count S k ≤ 24*n*w+12 := close_count hs hx hn hw u.e u.f u.g
  have a4 : count S l ≤ 24*n*w+12 := close_count hs hy hn hw u.e u.f u.g
  refine (count_or S i (fun q => j q ∨ k q ∨ l q)).trans ?_
  linarith only [a1,a2,a3,a4,count_or S j (fun q => k q ∨ l q),count_or S k l]

end
end ContactBoard
