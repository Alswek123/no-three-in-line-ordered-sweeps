import MaxRect
import MaxHit

namespace MCap
open Finset
noncomputable section
open scoped Classical

def lane (n m : ℕ) (z : Pt) : ℕ := if toward n z.2 = toward n z.1 then 0 else m

def liftBy (p n : ℕ) (z : Pt) : ℤ :=
  if toward n z.2 = toward n z.1 then 2*(p:ℤ) else -2*(p:ℤ)

variable {p q m n t d S : ℕ} {z : Pt}

lemma lane_le (n m : ℕ) (z : Pt) : lane n m z ≤ m := by unfold lane; split <;> omega

lemma lane_spec (ht : lane n m z ≤ t) (ht' : t < lane n m z + m) :
    t < 2*m ∧ correct n m z t := by
  unfold correct
  unfold lane at *
  split_ifs at * <;> simp_all <;> omega

lemma slope_lift (c : correct n m z t) (p S : ℕ) :
    slope p m t S = S + liftBy p n z := by
  unfold slope liftBy
  rw [if_congr c rfl rfl]

variable [Fact p.Prime] {ξ ζ : ZMod p}

def rise (ξ ζ : ZMod p) (t : ℕ) : ℕ :=
  ((t:ZMod p)+ξ+ζ*((t:ZMod p)-ξ)⁻¹).val

def usable (n m : ℕ) (z : Pt) (ξ ζ : ZMod p) (t : ℕ) : Prop :=
  correct n m z t ∧ (ζ = 0 ∨ (t:ZMod p) ≠ ξ) ∧ wide p m (rise ξ ζ t)

def marks (n m : ℕ) (z : Pt) (ξ ζ : ZMod p) (d : ℕ) :=
  (range (2*m)).filter fun t => usable n m z ξ ζ t ∧ d ∣ (slope p m t (rise ξ ζ t)).natAbs

lemma mark_of (ht : lane n m z ≤ t) (ht' : t < lane n m z + m)
    (hne : ζ = 0 ∨ (t:ZMod p) ≠ ξ) (he : rise ξ ζ t = S) (hs : wide p m S)
    (hd : (d:ℤ) ∣ S + liftBy p n z) : t ∈ marks n m z ξ ζ d := by
  obtain ⟨hl,hc⟩ := lane_spec ht ht'
  apply mem_filter.mpr
  rw [slope_lift hc,he]
  exact ⟨mem_range.mpr hl,⟨hc,hne,by rwa [he]⟩,Int.natCast_dvd.mp hd⟩

lemma rise_aligned (ex : (z.1:ZMod p) = (q:ZMod p)*ξ) (ey : ζ = ξ^2-z.2)
    (hne : ζ = 0 ∨ (t:ZMod p) ≠ ξ) : aligned p q z t (rise ξ ζ t) := by
  have h : ((t:ZMod p)-ξ)*(ζ*((t:ZMod p)-ξ)⁻¹) = ζ := by
    rcases hne with h|h
    · simp [h]
    · rw [mul_left_comm,mul_inv_cancel₀ (sub_ne_zero.mpr h),mul_one]
  unfold aligned rise
  rw [ex,ZMod.natCast_zmod_val]
  linear_combination -(q:ZMod p)*h - (q:ZMod p)*ey

lemma rise_arc {x : ZMod p} (e : arc ξ ζ x = ((t:ZMod p),(S:ZMod p)))
    (ht : t < p) (hs : S < p) (hx : x ≠ 0) :
    (ξ+x).val = t ∧ (t:ZMod p) ≠ ξ ∧ rise ξ ζ t = S := by
  have a : ξ+x = t := (Prod.mk.inj e).1
  have b : 2*ξ+x+ζ*x⁻¹ = S := (Prod.mk.inj e).2
  rw [a,ZMod.val_natCast_of_lt ht]
  refine ⟨rfl,by rw [← a]; simpa using hx,?_⟩
  unfold rise
  rw [← a,add_sub_cancel_left,show ξ+x+ξ = 2*ξ+x by ring,b,ZMod.val_natCast_of_lt hs]

end
end MCap
