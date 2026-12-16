import NoFillCounts

namespace NoFill
open Finset
noncomputable section
open scoped Classical

variable {z : ℝ} {a b k : ℕ}

theorem Cut.interval (h : Cut z b a k) (i : ℤ) :
    (low z (2*b) ≤ half i ↔ (a:ℤ) ≤ i) ∧
    (half i ≤ high z (2*b) ↔ i < (a:ℤ)+k) := by
  have e : low z (2*b)+high z (2*b)=(b:ℝ) := by
    unfold low high
    push_cast
    ring
  have f : (b:ℝ)=(k:ℝ)+2*a := by exact_mod_cast h.total
  unfold half
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro p
    have t : (a:ℤ) < i+1 := by exact_mod_cast (show (a:ℝ)<(i:ℝ)+1 by linarith only [h.lo,p])
    omega
  · intro p
    have t : (a:ℝ) ≤ i := by exact_mod_cast p
    linarith only [t,h.hi]
  · intro p
    exact_mod_cast (show (i:ℝ) < (a:ℝ)+k by linarith only [e,f,h.lo,p])
  intro p
  have t : (i:ℝ)+1 ≤ (a:ℝ)+k := by exact_mod_cast (show i+1 ≤ (a:ℤ)+k by omega)
  linarith only [e,f,h.hi,t]

theorem Cut.middle_sum (h : Cut z b a k) (f : ℝ → ℝ) :
    (∑ i ∈ block 0 b, if mid z (2*b) (half i) then f (half i) else 0) =
      ∑ i ∈ block a k, f (half i) := by
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  rw [mem_filter,in_block,in_block,mid,(h.interval i).1,(h.interval i).2]
  have := h.total
  omega

theorem Cut.outer_sum (h : Cut z b a k) (f : ℝ → ℝ) :
    (∑ i ∈ block 0 b, if high z (2*b) < half i then f (half i) else 0) =
      ∑ i ∈ block ((a:ℤ)+k) a, f (half i) := by
  rw [←sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext i
  rw [mem_filter,in_block,in_block,←not_le (a:=half i) (b:=high z (2*b)),(h.interval i).2]
  have := h.total
  omega

def farLin (z : ℝ) (m : ℕ) (x : ℝ) := if high z m < x then x else 0
def edgeSq (z : ℝ) (m : ℕ) (x : ℝ) := if mid z m x then 0 else x^2

theorem Cut.sum_far (h : Cut z b a k) :
    ∑ i ∈ block 0 b, farLin z (2*b) (half i)=(a:ℝ)*b-(a:ℝ)^2/2 := by
  unfold farLin
  rw [h.outer_sum (fun x => x)]
  unfold half
  rw [block_lin]
  have f : (b:ℝ)=(k:ℝ)+2*a := by exact_mod_cast h.total
  unfold midpoint
  rw [f];push_cast;ring

theorem Cut.sum_edge (h : Cut z b a k) :
    ∑ i ∈ block 0 b, edgeSq z (2*b) (half i) =
      ((b:ℝ)*(4*(b:ℝ)^2-1)-k*(3*(b:ℝ)^2+(k:ℝ)^2-1))/12 := by
  have e (x : ℝ) : edgeSq z (2*b) x=x^2-(if mid z (2*b) x then x^2 else 0) := by
    unfold edgeSq
    split <;> simp
  simp_rw [e]
  rw [sum_sub_distrib,h.middle_sum (fun x => x^2)]
  unfold half
  rw [block_sq,block_sq]
  have f : (b:ℝ)=(k:ℝ)+2*a := by exact_mod_cast h.total
  unfold midpoint
  rw [f];push_cast;ring

end
end NoFill
