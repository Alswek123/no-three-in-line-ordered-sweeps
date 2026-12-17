import CubeTurn

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

abbrev slant (S : Board) (c s : F) := strip S (some s) (c,0)
theorem slant_sum (S : Board) (c s : F) : (slant S c s).card =
    (cell S (c,0)).card + (cell S (c+s,1)).card + (cell S (c-s,-1)).card := by
  have e (v : F) : box (slant S c s) (fun p => u (some s) (base p)) v = cell S (c+s*v,v) :=
    strip_cut S (some s) (c,0) (c+s*v,v) (by simp [z])
  have g := box_sum (slant S c s) (fun p => u (some s) (base p))
  rw [fsum,e,e,e] at g
  simpa [sub_eq_add_neg] using g.symm

theorem Full.nine (hy : Full S y) : (row S y).card = 9 := by
  rw [← row_sum,fsum,hy,hy,hy]
theorem Full.sparse (h : Large S) (hy : Full S y) : Sparse S none (0,y) :=
  sparse_of_size h h.max (by rw [hy.nine];decide)

theorem Full.singles (h : Large S) (hy : Full S y) (c b : F) :
    (site S none (c,y) b).card = 1 := by
  have k (x) : (site S none (c,y) x).card ≤ 1 := by
    by_contra! hn
    have a := pair_four h (h.peak (hy c)) hn
    have t := strip_add S none (c,y)
    rw [hy c] at t
    change 3 + (rest S none (c,y)).card = (row S y).card at t
    rw [hy.nine] at t
    omega
  exact saturated (s:=cell S (c,y)) (f:=fun p => B (Z none p)) k (by rw [fCard,hy c]) b

theorem Full.simple (h : Large S) (hy : Full S y) (c : F) : Simple S (c,y) :=
  peak_simple h (h.peak (hy c))
structure Shape (S : Board) (k : ℕ) : Prop extends Large S where
  zero : Full S 0
  pos : ∀ c, (cell S (c,1)).card = k
  neg : ∀ c, (cell S (c,-1)).card = 4-k
  range : k = 2 ∨ k = 3

theorem sides (h : Large S) (h₀ : Full S 0) :
    (∀ d, (cell S (d,1)).card = (cell S (0,1)).card) ∧
    (∀ e, (cell S (e,-1)).card = (cell S (0,-1)).card) ∧
    (cell S (0,1)).card+(cell S (0,-1)).card = 4 := by
  let A (d : F) := (cell S (d,1)).card
  let D (d : F) := (cell S (d,-1)).card
  have e₀ := (pattern h (h.peak (h₀ 0))).count
  have r := all_rows S
  rw [h₀.nine,← row_sum,← row_sum,fsum,fsum] at r
  have count : A 0 + A 1 + A (-1) + (D 0 + D 1 + D (-1)) = 12 := by
    unfold A D
    omega
  have e (d e : F) : A d + D e = 0 ∨ 4 ≤ A d + D e := by
    let c := -d-e
    let s := e-d
    have p := (pattern h (h.peak (h₀ c))).sizes (some s)
    have sum := slant_sum S c s
    have a : c+s = d := by
      dsimp [c,s]
      linear_combination -d * three
    have b : c-s = e := by
      dsimp [c,s]
      linear_combination -e * three
    rw [h₀ c,a,b] at sum
    unfold slant at sum
    unfold A D
    omega
  have u₀ : A 0 ≤ 3 := h.max _
  have u₁ : A 1 ≤ 3 := h.max _
  have u₂ : A (-1) ≤ 3 := h.max _
  have low (d e' : F) : 4 ≤ A d + D e' := by
    rcases e d e' with g|g
    · have b₀ : D 0 ≤ 3 := h.max _
      have b₁ : D 1 ≤ 3 := h.max _
      have b₂ : D (-1) ≤ 3 := h.max _
      have g₀ := e d 0
      have g₁ := e d 1
      have g₂ := e d (-1)
      omega
    · exact g
  have lim (d : F) : A 0 + A 1 + A (-1) ≤ 3*A d := by
    have l := low d 0
    have m := low d 1
    have n := low d (-1)
    omega
  have u (d : F) : D 0 + D 1 + D (-1) ≤ 3*D d := by
    have l := low 0 d
    have m := low 1 d
    have n := low (-1) d
    omega
  have i := lim 0
  have j := lim 1
  have k := lim (-1)
  have l := u 0
  have m := u 1
  have n := u (-1)
  change (∀ d, A d = A 0) ∧ (∀ e, D e = D 0) ∧ A 0 + D 0 = 4
  refine ⟨fun d => ?_,fun d => ?_,by omega⟩ <;> rcases tri d with rfl|rfl|rfl <;> omega

theorem normal (h : Large S) : ∃ S' k, Shape S' k := by
  obtain ⟨s,hs,h₀⟩ := turn_full h
  obtain ⟨u,v,e⟩ := sides hs h₀
  have p := hs.max (0,1)
  have q := hs.max (0,-1)
  by_cases g : (cell s (0,1)).card = 1
  · refine ⟨s.image flipY,3,flipY_large hs,?_,?_,?_,Or.inr rfl⟩
    · intro c;rw [cell_flipY,neg_zero,h₀ c]
    · intro c;rw [cell_flipY,v c];omega
    · intro c;rw [cell_flipY,neg_neg,u c,g]
  · exact ⟨s,_,hs,h₀,u,fun c => by rw [v c];omega,by omega⟩

variable {m : ℕ}
theorem Shape.seven (h : Shape S m) (c s : F) : (slant S c s).card = 7 := by
  rw [slant_sum,h.zero,h.pos,h.neg]
  have t := h.range
  omega
theorem Shape.noThree (h : Shape S m) (c s : F) :
    Sparse S (some s) (c,0) :=
  sparse_of_size h.toLarge h.toLarge.max (by change 6 < (slant S c s).card;rw [h.seven];decide)

theorem Shape.flip (h : Shape S m) : Shape (S.image flipX) m :=
  ⟨flipX_large h.toLarge,fun c => by rw [cell_flipX,h.zero],fun c => by rw [cell_flipX,h.pos],
    fun c => by rw [cell_flipX,h.neg],h.range⟩

end Cube27
