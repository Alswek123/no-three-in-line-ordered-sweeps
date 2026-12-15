import TinySigns

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}

omit [Fintype F] in
theorem row_line (f : F → F) {i j : F} (ij : i ≠ j) :
    ∃ t : F, row f t j = row f t i :=
  ⟨_,(sl_row (f:=f) (g:=0) ij).mp rfl⟩

theorem line_relation (ht : (2:F) ≠ 0) (hf : Function.Bijective f)
    (hi : once f 0 i m) (hj : once f 0 j n)
    (u : row f m i ≠ row f m j) (v : row f n i ≠ row f n j) :
    (f i - f j)^2 = m*n*(i-j)^2 := by
  have ij : i ≠ j := by rintro rfl;contradiction
  obtain ⟨t,e⟩ := row_line f ij
  have h := relation ht hf hi hj ij e (by rintro rfl; exact u e.symm)
    (by rintro rfl;exact v e.symm)
  have : f i-f j = t*(i-j) := by unfold row at e;linear_combination -e
  rw [this,mul_pow,h]

theorem close (ht : (2:F) ≠ 0) (hf : Function.Bijective f)
    (hi : once f 0 i m) (hj : once f 0 j m)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (pi : row f m i = b) (pj : row f m j = b) (pk : row f m k = b)
    {u : F} (hu : once f 0 u n) (pu : b ≠ row f m u)
    (a : row f n i ≠ row f n u) (c : row f n j ≠ row f n u) :
    row f n k = row f n u := by
  have mi := midpoint hf hi hj ij ik jk pi pj pk
  have X := line_relation ht hf hi hu (pi.trans_ne pu) a
  have Y := line_relation ht hf hj hu (pj.trans_ne pu) c
  unfold row at pi pj pk ⊢
  have ei : f i = b+m*i := by linear_combination pi
  have ej : f j = b+m*j := by linear_combination pj
  rw [ei] at X
  rw [ej] at Y
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht (zero_slope hf hi)) (sub_ne_zero.mpr ij))
  linear_combination X - Y - m*(i-j)*(m-n)*mi + 2*m*(i-j)*pk

theorem parallel_trace {d e b c : F} (hi : once f g i 0)
    (pi : f i = b) (pj : f j = c) (bc : b ≠ c)
    (a : Trace f g i 0 d) (z : Trace f g j 0 e) :
    (d+e)*(i-j) = 2*(b-c) := by
  have ij : i ≠ j := fun w => bc (pi.symm.trans ((congrArg f w).trans pj))
  obtain ⟨t,r⟩ := row_line f ij
  have rel : b-c = t*(i-j) := by
    unfold row at r
    linear_combination -r-pi+pj
  have tn : t ≠ 0 := by intro h;apply bc;rw [h,zero_mul] at rel;exact sub_eq_zero.mp rel
  have h := product_sign hi ij r tn tn a z
  apply mul_left_cancel₀ tn
  linear_combination -(i-j)*h - 2*t*rel

theorem parallel_limit (ht : (2:F) ≠ 0) {b c : F} (bc : b ≠ c)
    (ij : i ≠ j) (hi : once f g i 0) (hj : once f g j 0)
    (pi : f i = b) (pj : f j = b)
    {u v : F} (uv : u ≠ v) (hu : once f g u 0) (hv : once f g v 0)
    (pu : f u = c) (pv : f v = c) : i+j=u+v := by
  obtain ⟨d,e⟩ := hi.trace
  obtain ⟨a,z⟩ := hj.trace
  have h (x : F) (hx : once f g x 0) (px : f x = c) :
      (d-a)*(i-x)*(j-x) = 2*(b-c)*(j-i) := by
    obtain ⟨w,hw⟩ := hx.trace
    have p := parallel_trace hi pi px bc e hw
    have q := parallel_trace hj pj px bc z hw
    linear_combination (j-x)*p - (i-x)*q
  have r := h u hu pu
  have s := h v hv pv
  have ne : d-a ≠ 0 := by
    intro k
    rw [k,zero_mul,zero_mul] at r
    exact (mul_ne_zero (mul_ne_zero ht (sub_ne_zero.mpr bc)) (sub_ne_zero.mpr ij.symm)) r.symm
  apply mul_left_cancel₀ (mul_ne_zero ne (sub_ne_zero.mpr uv))
  linear_combination s-r

end Small

end OddSecants
