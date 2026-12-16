import NoFillIncidence

namespace NoFill
open Prellberg.Conic Finset
noncomputable section

def coord (m : ℕ) (i : ℤ) : ℝ := (i:ℝ)+1/2-(m:ℝ)/2
def rad (m : ℕ) (i : ℤ) := |coord m i|

def low (z : ℝ) (m : ℕ) := (m:ℝ)/4-z*m/2
def high (z : ℝ) (m : ℕ) := (m:ℝ)/4+z*m/2
def mid (z : ℝ) (m : ℕ) (x : ℝ) : Prop := low z m ≤ x ∧ x ≤ high z m
def central (z : ℝ) (m : ℕ) := band ((m:ℝ)/2-z*m/4) ((m:ℝ)/2+z*m/4)
def window (z : ℝ) (m : ℕ) (t : ℝ) := band (t-(m:ℝ)/2+z*m/2) t
def mix (z : ℝ) (m : ℕ) (x y : ℝ) : Prop :=
  (x < low z m ∧ high z m < y) ∨ (high z m < x ∧ y < low z m)

def Site (z : ℝ) (m : ℕ) (t : ℝ) (p : Point) : Prop :=
  (mid z m (rad m p.1) ∧ mid z m (rad m p.2) ∧
    (U m p ∈ central z m ∨ V p ∈ central z m)) ∨
  (mix z m (rad m p.1) (rad m p.2) ∧
    U m p ∈ window z m t \ central z m ∧ V p ∈ window z m t \ central z m)

variable {z t : ℝ} {m : ℕ}

theorem never_int (hz : Rate z) (hm : 1 ≤ m) (j : ℤ) : z*m ≠ (j:ℝ) := by
  intro h
  have h0 : 0 < (j:ℝ) := h ▸ mul_pos hz.pos (by positivity)
  have jp : 0 ≤ j := by exact_mod_cast h0.le
  apply never_nat hz m hm j.toNat
  rw [h,←Int.cast_natCast,Int.toNat_of_nonneg jp]

theorem rad_off (hz : Rate z) (hm : 1 ≤ m) (i : ℤ) :
    rad m i ≠ low z m ∧ rad m i ≠ high z m := by
  have f : 2*rad m i=((|2*i+1-(m:ℤ)|:ℤ):ℝ) := by
    unfold rad coord
    rw [Int.cast_abs]
    push_cast
    rw [←abs_of_pos (show (0:ℝ)<2 by norm_num)]
    rw [←abs_mul]
    norm_num
    congr 1
    ring
  constructor
  · intro h
    apply never_int hz (m:=2*m) (by omega) ((m:ℤ)-2*|2*i+1-(m:ℤ)|)
    rw [Int.cast_sub,Int.cast_mul,←f]
    unfold low at h
    push_cast
    linarith only [h]
  intro h
  apply never_int hz (m:=2*m) (by omega) (2*|2*i+1-(m:ℤ)|-(m:ℤ))
  rw [Int.cast_sub,Int.cast_mul,←f]
  unfold high at h
  push_cast
  linarith only [h]

theorem central_off (hz : Rate z) (hm : 1 ≤ m) (j : ℤ) :
    (j:ℝ) ≠ (m:ℝ)/2-z*m/4 ∧ (j:ℝ) ≠ (m:ℝ)/2+z*m/4 := by
  constructor
  · intro h
    apply never_int hz hm (2*(m:ℤ)-4*j)
    push_cast
    linarith only [h]
  intro h
  apply never_int hz hm (4*j-2*(m:ℤ))
  push_cast
  linarith only [h]

theorem projected (m : ℕ) (p : Point) :
    ((U m p : ℝ)=rad m p.1+rad m p.2 ∧
     (V p : ℝ)=max (rad m p.1) (rad m p.2)-min (rad m p.1) (rad m p.2)) ∨
    ((V p : ℝ)=rad m p.1+rad m p.2 ∧
     (U m p : ℝ)=max (rad m p.1) (rad m p.2)-min (rad m p.1) (rad m p.2)) := by
  have h := ContactBoard.axes (coord m p.1,coord m p.2)
  simp only [Board.Profile.first,Board.Profile.last] at h
  have a : (U m p : ℝ)=|coord m p.1+coord m p.2| := by
    unfold U ContactBoard.a coord
    push_cast
    congr 1
    ring
  have b : (V p : ℝ)=|coord m p.1-coord m p.2| := by
    unfold V ContactBoard.b coord
    push_cast
    congr 1
    ring
  rw [a,b]
  unfold rad
  rcases h with ⟨x,y⟩|⟨x,y⟩
  · left; constructor <;> linarith only [x,y,max_add_min |coord m p.1| |coord m p.2|]
  right; constructor <;> linarith only [x,y,max_add_min |coord m p.1| |coord m p.2|]

end
end NoFill
