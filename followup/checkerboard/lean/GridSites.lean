import Rounding

/-! The finite chessboard and its four kinds of lines. -/
open MeasureTheory intervalIntegral
namespace Board.Grid
noncomputable section

def sites (n : ℕ) (e : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Ico 0 (n:ℤ)) ×ˢ (Finset.Ico 0 (n:ℤ))).filter fun p => (p.1+p.2-e)%2 = 0

abbrev Site (n : ℕ) (e : ℤ) := ↥(sites n e)

theorem on_board {n : ℕ} {e : ℤ} (x y : ℤ) :
    (x,y) ∈ sites n e ↔ (0 ≤ x ∧ x < n) ∧ (0 ≤ y ∧ y < n) ∧ (x+y-e)%2 = 0 := by
  simp only [sites,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico,and_assoc]

def level (e : ℤ) (r : Fin 4) (p : ℤ × ℤ) : ℤ :=
  if r = 0 then p.1 else if r = 1 then p.2 else
  if r = 2 then (p.1+p.2-e)/2 else (p.1-p.2-e)/2

def levels (n : ℕ) (e : ℤ) (r : Fin 4) := (sites n e).image (level e r)

theorem belongs {n : ℕ} {e : ℤ} (q : Site n e) (r : Fin 4) :
    level e r q ∈ levels n e r :=
  Finset.mem_image_of_mem _ q.property

def cost4 (p : Fin 4 → ℤ → ℝ) (e : ℤ) (x y : ℤ) :=
  p 0 x+p 1 y+p 2 ((x+y-e)/2)+p 3 ((x-y-e)/2)

theorem cost_sum (p : Fin 4 → ℤ → ℝ) (e : ℤ) (q : ℤ × ℤ) :
    (∑ r : Fin 4, p r (level e r q)) = cost4 p e q.1 q.2 := by
  rw [Fin.sum_univ_four]
  rfl

def load {n : ℕ} {e : ℤ} (w : Site n e → ℝ) (r : Fin 4) (k : ℤ) :=
  ∑ p : Site n e, if level e r p = k then w p else 0

def Pack {n : ℕ} {e : ℤ} (w : Site n e → ℝ) : Prop :=
  (∀ p, 0 ≤ w p) ∧ ∀ r k, load w r k ≤ 2

def values (n : ℕ) (e : ℤ) : Set ℝ :=
  {s | ∃ w : Site n e → ℝ, Pack w ∧ (∑ p, w p) = s}

def optimum (n : ℕ) (e : ℤ) := sSup (values n e)

def GridCover (n : ℕ) (e : ℤ) (p : Fin 4 → ℤ → ℝ) : Prop :=
  (∀ r k, 0 ≤ p r k) ∧ ∀ q : Site n e, 1 ≤ cost4 p e q.val.1 q.val.2

def invoice (n : ℕ) (e : ℤ) (p : Fin 4 → ℤ → ℝ) :=
  2 * ∑ r, ∑ k ∈ levels n e r, p r k

theorem inside_near {n : ℕ} {x : ℝ} {i : ℤ}
    (lo : 1 ≤ x) (hi : x ≤ (n:ℝ)-2) (a : x-2 < i) (b : (i:ℝ) < x+2) :
    0 ≤ i ∧ i < n := by
  have u : (-1:ℝ) < i := by linarith
  have v : (i:ℝ) < n := by linarith
  have u' : (-1:ℤ) < i := by exact_mod_cast u
  have v' : i < (n:ℤ) := by exact_mod_cast v
  omega

theorem rnd_site {n : ℕ} (e : ℤ) (r t : ℝ)
    (lo : 1 ≤ r+t+e) (hi : r+t+e ≤ (n:ℝ)-2)
    (lo' : 1 ≤ r-t) (hi' : r-t ≤ (n:ℝ)-2)
    {u v : ℝ} (hu : u ∈ basic) (hv : v ∈ basic) :
    (rowR r t e u v,colR r t u v) ∈ sites n e := by
  have h := near_bounds (r+u+v)
  have k := near_bounds (t+u-v)
  obtain ⟨u₁,u₂⟩ := hu
  obtain ⟨v₁,v₂⟩ := hv
  rw [on_board]
  unfold rowR colR fstR sndR
  refine ⟨inside_near lo hi ?_ ?_,inside_near lo' hi' ?_ ?_,?_⟩
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith
  · omega

theorem cost_round (F : Fin 4 → ℤ → ℝ) (e : ℤ) (r t u v : ℝ) :
    cost4 F e (rowR r t e u v) (colR r t u v) =
      F 0 (rowR r t e u v) + F 1 (colR r t u v) + F 2 (fstR r u v) + F 3 (sndR t u v) := by
  have i : (rowR r t e u v+colR r t u v-e)/2=fstR r u v := by
    unfold rowR colR
    omega
  have j : (rowR r t e u v-colR r t u v-e)/2=sndR t u v := by
    unfold rowR colR
    omega
  rw [cost4,i,j]

end
end Board.Grid
