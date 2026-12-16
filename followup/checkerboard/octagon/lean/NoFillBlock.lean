import NoFillAlgebra

namespace NoFill
open Finset
noncomputable section

def block (l : ℤ) (n : ℕ) := Ico l (l+n)
def midpoint (l : ℤ) (n : ℕ) : ℝ := l+((n:ℝ)-1)/2

@[simp] theorem in_block {i l : ℤ} {n : ℕ} : i ∈ block l n ↔ l ≤ i ∧ i < l+n :=
  mem_Ico

@[simp] theorem block_card (l : ℤ) (n : ℕ) : (block l n).card=n := by
  simp [block,Int.card_Ico]

theorem block_sum {M : Type*} [AddCommMonoid M] (l : ℤ) (m n : ℕ) (f : ℤ → M) :
    ∑ i ∈ block l (m+n), f i =
    ∑ i ∈ block l m, f i + ∑ i ∈ block (l+m) n, f i := by
  have eq : block l (m+n)=block l m ∪ block (l+m) n := by
    ext i
    simp only [in_block,mem_union]
    omega
  have d : Disjoint (block l m) (block (l+m) n) := by
    rw [disjoint_left]
    simp only [in_block]
    omega
  rw [eq, sum_union d]

@[simp] theorem block_singleton (l : ℤ) : block l 1={l} := by
  ext x
  simp only [in_block,mem_singleton]
  omega

theorem block_lin (l : ℤ) (n : ℕ) (s : ℝ) :
    ∑ i ∈ block l n, ((i:ℝ)+s)=n*(midpoint l n+s) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block_sum,ih,block_singleton,sum_singleton]
    unfold midpoint
    push_cast
    ring

theorem block_sq (l : ℤ) (n : ℕ) (s : ℝ) :
    ∑ i ∈ block l n, ((i:ℝ)+s)^2=n*((midpoint l n+s)^2+((n:ℝ)^2-1)/12) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block_sum,ih,block_singleton,sum_singleton]
    unfold midpoint
    push_cast
    ring

def band (lo hi : ℝ) := Icc ⌈lo⌉ ⌊hi⌋

theorem in_band {lo hi : ℝ} {i : ℤ} : i ∈ band lo hi ↔ lo ≤ (i:ℝ) ∧ (i:ℝ) ≤ hi := by
  rw [band, mem_Icc, Int.ceil_le, Int.le_floor]

theorem band_block (lo hi : ℝ) : band lo hi = block ⌈lo⌉ (band lo hi).card := by
  ext x
  rw [in_block]
  unfold band
  rw [Int.card_Icc,mem_Icc]
  omega

theorem band_length {lo hi : ℝ} (h : lo ≤ hi) :
    ((band lo hi).card : ℝ) ≤ hi-lo+1 := by
  unfold band
  rw [Int.card_Icc]
  by_cases a : 0 ≤ ⌊hi⌋+1-⌈lo⌉
  · have t := Int.toNat_of_nonneg a
    have s := congrArg (fun x : ℤ => (x:ℝ)) t
    push_cast at s
    linarith only [s,Int.floor_le hi,Int.le_ceil lo]
  have x : (⌊hi⌋+1-⌈lo⌉).toNat=0 := by omega
  rw [x,Nat.cast_zero]
  linarith only [h]

theorem centered {w : ℕ} (ho : w%2=1) (l : ℤ) :
    midpoint l w=((l+(w/2:ℕ):ℤ):ℝ) := by
  have t : (w:ℝ)=2*((w/2:ℕ):ℝ)+1 := by exact_mod_cast (show w=2*(w/2)+1 by omega)
  unfold midpoint
  rw [Int.cast_add,Int.cast_natCast]
  linarith only [t]

end
end NoFill
