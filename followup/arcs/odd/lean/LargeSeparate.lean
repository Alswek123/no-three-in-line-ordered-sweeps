import LargeJets

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {p q : Bi K} {z : K × K} {m n : ℕ}

def fan (z : K × K) : Graphs K K where
  line i := C i * X + C (z.2-i*z.1)
  small i := by rw [natDegree_add_C]; simpa using natDegree_C_mul_X_pow_le i 1
  sep {i j} ne := by
    rw [add_sub_add_comm,← sub_mul,← map_sub,← map_sub,natDegree_add_C,
      natDegree_C_mul_X _ (sub_ne_zero.mpr ne)]

theorem fan_through (z : K × K) (a : K) : ((fan z).line a).eval z.1 = z.2 := by
  simp [fan]

theorem Thick.zero [Infinite K] (h : Thick z n p) (hp : p ∈ plane K n) : p = 0 := by
  rcases plane_mem.mp hp with e|hd
  · exact e
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq K n
  refine (fan z).small_zero s (fun a _ => ?_) (by omega)
  by_contra he
  have t := natDegree_le_of_dvd (h _ (fan_through z a)) he
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at t
  have := td_eval (p:=p) ((fan z).small a)
  omega

theorem Thick.pow (h : Thick z m p) (r : ℕ) : Thick z (m*r) (p^r) := by
  intro b hb
  rw [pow_mul,eval_pow]
  exact pow_dvd_pow_of_dvd (h b hb) r

theorem td_pow_le (p : Bi K) (n : ℕ) : td (p^n) ≤ n*td p := by
  unfold td
  rw [map_pow,natDegree_pow]

def away (z w : K × K) := if z.1 = w.1 then DY w else DX w

theorem away_small (z w : K × K) : td (away z w) = 1 := by
  unfold away
  split <;> simp

theorem away_hit (z w : K × K) : value w (away z w) = 0 := by
  unfold away
  split <;> simp [DY,DX,value]

theorem away_miss {z w : K × K} (h : z ≠ w) : value z (away z w) ≠ 0 := by
  unfold away
  split
  next e => simpa [DY,value,sub_eq_zero] using (show z.2 ≠ w.2 from fun t => h (Prod.ext e t))
  next e => simpa [DX,value,sub_eq_zero] using e

variable (s : Finset (K × K)) (a : K × K → ℕ)

def barrier (z : K × K) := ∏ w ∈ s, (away z w)^(a w)

theorem barrier_deg (z : K × K) : td (barrier s a z) ≤ ∑ w ∈ s,a w := by
  induction s using Finset.induction_on with
  | empty => simp [barrier,td]
  | @insert w s hw ih =>
    unfold barrier at *
    rw [prod_insert hw,sum_insert hw]
    apply (td_mul_le _ _).trans
    exact Nat.add_le_add ((td_pow_le _ _).trans (by rw [away_small,mul_one])) ih

theorem barrier_thick (z : K × K) {w} (hw : w ∈ s) : Thick w (a w) (barrier s a z) := by
  unfold barrier
  rw [← mul_prod_erase _ _ hw]
  have hv := (thick_one.mpr (away_hit z w)).pow (a w)
  rw [one_mul] at hv
  exact hv.mul_right _

theorem barrier_nonzero (hz : z ∉ s) : value z (barrier s a z) ≠ 0 := by
  rw [barrier,map_prod]
  refine prod_ne_zero_iff.mpr (fun w hw => ?_)
  rw [map_pow]
  exact pow_ne_zero _ (away_miss (by rintro rfl; exact hz hw))

/-- A space with prescribed orders of vanishing at finitely many points. -/
def vanish (n : ℕ) : Submodule K (Bi K) where
  carrier := {p | p ∈ plane K n ∧ ∀ z ∈ s, Thick z (a z) p}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => thick_zero _ _⟩
  add_mem' := by
    intro p q hp hq
    exact ⟨Submodule.add_mem _ hp.1 hq.1,fun w hw => (hp.2 w hw).add (hq.2 w hw)⟩
  smul_mem' := by
    intro c p h
    exact ⟨Submodule.smul_mem _ c h.1,fun w hw => (fat w (a w)).smul_mem c (h.2 w hw)⟩

theorem mem_vanish : p ∈ vanish s a n ↔ p ∈ plane K n ∧ ∀ w ∈ s,Thick w (a w) p := Iff.rfl

theorem vanish_le (n : ℕ) : vanish s a n ≤ plane K n := fun _ h => h.1

instance vanish_finite (n : ℕ) : FiniteDimensional K (vanish s a n) :=
  Submodule.finiteDimensional_of_le (vanish_le s a n)

theorem vanish_insert (n : ℕ) (z : K × K) :
    vanish (insert z s) a n = vanish s a n ⊓ fat z (a z) := by
  ext1 p
  simp only [mem_vanish,Submodule.mem_inf,mem_fat,forall_mem_insert]
  tauto

end Larger

end OddSecants
