import NoFillZones

namespace NoFill
open Finset
noncomputable section

def half (i : ℤ) : ℝ := (i:ℝ)+1/2

theorem radial_pair {M : Type*} [AddCommMonoid M] (f : ℝ → M) (b : ℕ) (x : ℝ)
    (hx : 1/2 ≤ x) :
    ∑ i ∈ block 0 b, f |(i:ℝ)+1-(b:ℝ)-x| = ∑ i ∈ block 0 b, f ((i:ℝ)+x) := by
  apply sum_nbij' (fun i => (b:ℤ)-1-i) (fun i => (b:ℤ)-1-i)
  · simp only [in_block];omega
  · simp only [in_block];omega
  · intros;omega
  · intros;omega
  intro i hi
  have v : (i:ℝ)+1 ≤ b := by
    rw [in_block] at hi
    exact_mod_cast (show i+1 ≤ b by omega)
  rw [abs_of_nonpos (by linarith only [hx,v] : (i:ℝ)+1-b-x ≤ 0)]
  push_cast
  congr 1
  ring

theorem radial_shift {M : Type*} [AddCommMonoid M] (f : ℝ → M) (l : ℤ) (b : ℕ)
    (x : ℝ) (hx : 1/2 ≤ x) :
    ∑ i ∈ block l b, f |(i:ℝ)-l+x| = ∑ i ∈ block 0 b, f ((i:ℝ)+x) := by
  apply sum_nbij' (fun i => i-l) (fun i => i+l)
  · simp only [in_block];omega
  · simp only [in_block];omega
  · intros;omega
  · intros;omega
  intro i hi
  have h : (l:ℝ) ≤ i := by exact_mod_cast (in_block.mp hi).1
  rw [Int.cast_sub,abs_of_nonneg (by linarith)]

theorem radial_even (f : ℝ → ℝ) (b : ℕ) :
    ∑ i ∈ block 0 (2*b), f (rad (2*b) i) = 2*∑ i ∈ block 0 b, f (half i) := by
  have e (i : ℤ) : rad (2*b) i=|(i:ℝ)+1-(b:ℝ)-1/2| := by
    unfold rad coord; push_cast;congr 1;ring
  have a (i : ℤ) : rad (2*b) i=|(i:ℝ)-((b:ℤ):ℝ)+1/2| := by
    unfold rad coord;push_cast;congr 1;ring
  rw [show 2*b=b+b by omega,block_sum,zero_add,←show 2*b=b+b by omega]
  have l := radial_pair f b (1/2) le_rfl
  have r := radial_shift f b b (1/2) le_rfl
  simp_rw [←e] at l
  simp_rw [←a] at r
  unfold half
  rw [l,r,two_mul]

theorem radial_odd (f : ℝ → ℤ) (b : ℕ) :
    ∑ i ∈ block 0 (2*b+1), f (rad (2*b+1) i) =
      2*(∑ i ∈ block 0 b, f ((i:ℝ)+1))+f 0 := by
  have e (i : ℤ) : rad (2*b+1) i=|(i:ℝ)+1-(b:ℝ)-1| := by
    unfold rad coord;push_cast;congr 1;ring
  have a (i : ℤ) : rad (2*b+1) i=|(i:ℝ)-(((b:ℤ)+1):ℤ)+1| := by
    unfold rad coord;push_cast;congr 1;ring
  have h : rad (2*b+1) b=0 := by rw [e]; simp
  rw [show 2*b+1=b+(1+b) by omega,block_sum,zero_add,block_sum (b:ℤ),
    block_singleton,sum_singleton,Nat.cast_one,←show 2*b+1=b+(1+b) by omega,h]
  have l := radial_pair f b 1 (by norm_num)
  have r := radial_shift f (b+1) b 1 (by norm_num)
  simp_rw [←e] at l
  simp_rw [←a] at r
  rw [l,r]; ring

end
end NoFill
