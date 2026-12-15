import LargeBezout

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {z : K × K} {p q : Bi K} {n : ℕ}

theorem thick_fan [Infinite K] {s : Finset K} (hcard : n ≤ s.card)
    (h : ∀ i ∈ s,(X-C z.1)^n ∣ p.eval ((fan z).line i)) : Thick z n p := by
  obtain ⟨v,hv,he⟩ := representative z n p
  suffices v = 0 by simpa only [this,sub_zero] using he
  rcases plane_mem.mp hv with h0|hd
  · exact h0
  refine (fan z).small_zero s (fun i hi => ?_) (by omega)
  have a := he _ (fan_through z i)
  rw [eval_sub] at a
  have t := dvd_sub (h i hi) a
  rw [sub_sub_cancel] at t
  by_contra h0
  have b := natDegree_le_of_dvd t h0
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at b
  have := td_eval (p:=v) ((fan z).small i)
  omega

theorem thick_DX (z : K × K) : Thick z 1 (DX z) :=
  thick_one.mpr (by simp [value,DX])

theorem thick_DY (z : K × K) : Thick z 1 (DY z) :=
  thick_one.mpr (by simp [value,DY])

theorem thick_power {m : ℕ} (h : Thick z 1 p) : Thick z m (p^m) := by
  simpa only [one_mul] using h.pow m

/-- Strip the first power of y-y0 from a polynomial, preserving the
remaining order. This gives a two-variable Taylor expansion by iteration. -/
theorem Thick.split [Infinite K] (h : Thick z (n+1) p) :
    ∃ u v : Bi K, Thick z n v ∧ p = (DX z)^(n+1)*u + DY z*v := by
  obtain ⟨v,hv⟩ := X_sub_C_dvd_sub_C_eval (a:=C z.2) (p:=p)
  obtain ⟨u,hu⟩ := h (C z.2) eval_C
  rw [hu,map_mul,map_pow] at hv
  change p - (DX z)^(n+1)*C u = DY z*v at hv
  refine ⟨C u,v,?_,(sub_eq_iff_eq_add'.mp hv)⟩
  have hv' : Thick z (n+1) (DY z*v) := by
    rw [← hv]
    exact h.sub ((thick_power (thick_DX z)).mul_right _)
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq K (n+1)
  apply thick_fan (s:=s.erase 0) (by
    rw [card_erase_eq_ite]
    split <;> omega)
  intro i hi
  have hne := (mem_erase.mp hi).1
  have a := hv' _ (fan_through z i)
  have eq : (DY z).eval ((fan z).line i) = C i * (X-C z.1) := by
    simp [DY,fan]
    ring
  rw [eval_mul,eq,mul_comm (C i),mul_assoc,pow_succ',mul_dvd_mul_iff_left
    (X_sub_C_ne_zero _),(isUnit_C.mpr (isUnit_iff_ne_zero.mpr hne)).dvd_mul_left] at a
  exact a

theorem Thick.pieces [Infinite K] (h : Thick z (n+1) p) :
    ∃ u v : Bi K,Thick z n u ∧ Thick z n v ∧ p = DX z*u + DY z*v := by
  obtain ⟨u,v,hv,e⟩ := h.split
  exact ⟨_,v,(thick_power (m:=n) (thick_DX z)).mul_right u,hv,
    by rw [e,pow_succ',mul_assoc]⟩

theorem Thick.piecesAt [Infinite K] (p : Bi K) (z : K × K) :
    ∃ u v : Bi K,p = cc (value z p) + DX z*u + DY z*v := by
  have h : Thick z 1 (p-cc (value z p)) := by
    rw [thick_one,map_sub,sub_eq_zero]
    simp [value,cc]
  obtain ⟨u,v,_,_,he⟩ := Thick.pieces (n:=0) h
  exact ⟨u,v,by rw [add_assoc,← he,add_sub_cancel]⟩

end Larger

end OddSecants
