import Board22

/-! A witness on the odd colour of the 23 by 23 grid. The even-colour
witness is Max Cohen's July 2026 example from
https://github.com/cohenmax95/checkerboard-no-three-in-line-n23/blob/main/construction_p0_35.json
The external exclusion of 36 points is not a hypothesis of this file. -/
namespace Prellberg.Board23
open Board Board.Grid Conic

def oddColour : List Point :=
  [(0,5), (0,15), (1,6), (1,16), (2,3), (2,19), (3,6),
   (3,10), (4,5), (4,15), (5,2), (5,22), (6,19), (7,20),
   (8,17), (9,2), (9,4), (10,1), (10,21), (11,20), (14,1),
   (15,22), (16,7), (17,0), (17,4), (18,17), (18,21), (19,14),
   (19,18), (20,3), (20,9), (21,14), (21,18), (22,7), (22,11)]

def evenColour : List Point :=
  [(0,10), (0,12), (1,7), (1,13), (2,8), (2,20), (3,17),
   (4,2), (4,20), (5,1), (5,3), (6,10), (8,4), (8,22),
   (9,17), (11,15), (12,22), (13,1), (13,21), (14,16), (15,5),
   (16,0), (16,2), (17,5), (17,11), (18,0), (18,18), (19,19),
   (19,21), (20,4), (20,12), (21,7), (21,11), (22,14), (22,16)]

theorem place (l : List Point) (e : ℤ)
    (geom : Board22.triples l = true) (unique : l.Nodup) (len : l.length = 35)
    (ok : ∀ p ∈ l, 0 ≤ p.1 ∧ p.1 < 23 ∧ 0 ≤ p.2 ∧ p.2 < 23 ∧ (p.1+p.2)%2=e) :
    35 ≤ Dmono 23 e := by
  have size : l.toFinset.card = 35 := (List.toFinset_card_of_nodup unique).trans len
  rw [← size]
  refine counted ?_ (Board22.triples_sound l geom)
  intro p hp
  simp only [cells, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  have := ok p (List.mem_toFinset.mp hp)
  omega

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem odd_lower : 35 ≤ Dmono 23 1 :=
  place oddColour 1 (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)

theorem even_lower : 35 ≤ Dmono 23 0 :=
  place evenColour 0 (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)

theorem bounds (e : ℤ) (he : e=0 ∨ e=1) :
    35 ≤ Dmono 23 e ∧ Dmono 23 e ≤ 36 := by
  obtain ⟨r⟩ := rootExists
  have h := integer_bound 23 e he
  rw [lp_eq 23 he] at h
  have q : (Dmono 23 e : ℝ) < 37 := by
    have u := h.trans (upper_rate r 23 (by decide) e)
    norm_num at u
    linarith [(alpha_range r).2]
  refine ⟨?_, Nat.le_of_lt_succ (by exact_mod_cast q)⟩
  rcases he with rfl|rfl
  · exact even_lower
  · exact odd_lower

#print axioms Prellberg.Board23.odd_lower
#print axioms Prellberg.Board23.bounds
end Prellberg.Board23
