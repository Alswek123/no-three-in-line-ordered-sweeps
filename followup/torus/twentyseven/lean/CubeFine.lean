import CubeMeet

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

variable {m : ℕ} {c s δ : F}

def coord (s : F) (p : Pt) : D := (tail (Z (some s) p) : D)
def value (s t : F) (p : Pt) : D := coord s p - I t*(p.2:D)

theorem val_digits (s t : F) (p : Pt) :
    value s t p = I (T (some s) t p) + E (W (some s) t p) := by
  have h := e_split (tail (Z (some s) p) - R t * U (some s) p)
  simp only [Int.cast_sub,Int.cast_mul,r_cast] at h
  exact h

theorem val_four {w : Pt} (h : Cap 27 27 S) (hp : p ∈ beam S (some s) a t y)
    (hq : q ∈ beam S (some s) a t y) (hr : r ∈ beam S (some s) a t y)
    (hw : w ∈ beam S (some s) a t y) (pq : p ≠ q) (e : (p.2:F) = q.2)
    (pr : (p.2:F) ≠ r.2) (pw : (p.2:F) ≠ w.2) (rw' : (r.2:F) ≠ w.2) :
    value s t p + value s t q = value s t r + value s t w := by
  have f := beam_four_eq h hp hq hr hw pq e pr pw rw'
  simp only [val_digits,(in_box.mp hp).2,(in_box.mp hq).2,(in_box.mp hr).2,(in_box.mp hw).2]
  have k := congrArg E f
  rw [map_add,map_add] at k
  linear_combination k

def off (c δ s : F) : D := (tail (R c - R s*R δ) : D)
theorem coord_eq (e : base p = (c,δ)) :
    coord s p = off c δ s + ((tail p.1):D) - I s*((tail p.2):D) := by
  have a : (p.1:F) = c := congrArg Prod.fst e
  have b : (p.2:F) = δ := congrArg Prod.snd e
  have i := split_low p.1
  have j := split_low p.2
  rw [a] at i
  rw [b] at j
  have f : Z (some s) p = R c-R s*R δ+3*(tail p.1-R s*tail p.2) := by
    simp only [Z]
    linear_combination -i+R s*j
  unfold coord
  rw [f,tail_step,Int.cast_add,Int.cast_sub,Int.cast_mul]
  unfold off I
  ring

theorem i_diff : ∀ y : F, I (y+1)-I y = 1-E (if y=1 then 1 else 0) := by decide

namespace Block
variable (A : Block S c δ)
def part (s y : F) : D := (A.X y:D)-I s*(A.Y y:D)
theorem coords (s y : F) : coord s (A.p y) = off c δ s + A.part s y := by
  rw [coord_eq (A.base_p y)]
  unfold part X Y
  ring
theorem lowY (y : F) : ((A.p y).2 : F) = δ := congrArg Prod.snd (A.base_p y)
theorem beam_eq (p' s t y : F) :
    A.p p' ∈ beam S (some s) (c-s*δ,0) t y ↔ B (Z (some s) (A.p p')) = y+t*δ := by
  have e : A.p p' ∈ strip S (some s) (c-s*δ,0) :=
    in_strip (A.mem p') (by simp [z])
  rw [in_box,and_iff_right e,T,A.base_p]
  exact sub_eq_iff_eq_add

theorem step (e : PairAt A s t) :
    A.part s (A.minus s) - A.part s (A.plus s) = E t := by
  have f : value s t (A.p (A.plus s)) = value s t (A.p (A.minus s)) := by
    unfold PairAt at e
    simp only [val_digits,T,A.base_p,A.plus_z,A.minus_z,e]
  rw [value,value,A.coords,A.coords,A.y_full,A.y_full] at f
  have u : A.minus s-A.plus s = 1 := by unfold minus plus;fring
  have v : I t*(E (A.minus s) - E (A.plus s)) = E t := by
    rw [← map_sub,u,e_mul,mul_one]
  linear_combination -f+v

def slope (y : F) : F := A.b + A.a - A.a*y
theorem slope_inj : Function.Injective A.slope := by
  intro x y e
  unfold slope at e
  exact mul_left_cancel₀ A.nz (sub_right_inj.mp e)
theorem centre_step (y : F) : A.middle (A.slope y) = y-1 := by
  unfold middle slope
  linear_combination (y-1)*(sq_one A.a A.nz)
theorem cyclic (θ : F → F) (e : ∀ s, PairAt A s (θ s)) (y : F) :
    A.part (A.slope y) (y+1) - A.part (A.slope y) y = E (θ (A.slope y)) := by
  have h := A.step (e (A.slope y))
  have f : A.minus (A.slope y) = y+1 := by rw [minus,A.centre_step];fring
  have g : A.plus (A.slope y) = y := by rw [plus,A.centre_step,sub_add_cancel]
  rwa [f,g] at h

theorem step_sum (θ : F → F) (e : ∀ s, PairAt A s (θ s)) :
    (∑ s, θ s) = A.b+A.a*A.g := by
  let u (y : F) := A.slope y * ((if y=1 then 1 else 0)+A.VY y-A.VY (y+1))
  have k (y : F) :
      E (θ (A.slope y)) = ((A.X (y+1):D)-(A.X y:D)) - I (A.slope y) + E (u y) := by
    rw [← A.cyclic θ e]
    have g := i_diff y
    simp only [part,A.y_split,u,← e_mul,map_sub,map_add]
    linear_combination -I (A.slope y)*g
  have s := sum_congr (rfl : (univ:Finset F) = univ) (fun y _ => k y)
  rw [e_sum,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,
    movePlus (fun y => (A.X y:D)),sub_self,perm_sum I A.slope A.slope_inj,i_sum,sub_self,zero_add,
    e_sum] at s
  rw [← perm_sum θ A.slope A.slope_inj,E_inj s]
  rw [fsum]
  unfold u slope g
  simp only [fsum,show (1:F)+1 = -1 by decide,show (1:F) ≠ 0 by decide,zero_ne_one,
    neg_eq_iff_eq_neg,neg_ne,if_false,if_true,neg_add_cancel,zero_add]
  fring

end Block

end Cube27
