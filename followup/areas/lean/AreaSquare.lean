import AreaDivide
import AreaPencil

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

variable [Fact p.Prime] {P : I → Point}

/-- On a residue line modulo p, divide its normal coordinate by p.
The resulting determinants agree with the old ones up to sign and a factor p. -/
theorem strip_line [Fintype I] (h : Avoid (p*p) P) (hp : 3 ≤ p)
    (d : Option (ZMod p)) (c : ZMod p)
    (r : ∀ i, intercept d (red p P i) = c) : Fintype.card I ≤ p+1 := by
  have b : Limit p (p+1) := prime Fact.out hp
  cases d with
  | none => exact h.strip b c r
  | some d =>
    let z : ℤ := d.cast
    let W : I → Point := fun i => ((P i).2-z*(P i).1,(P i).1)
    have H : Avoid (p*p) W := by
      intro i j k ij ik jk hc
      have e : det (W i) (W j) (W k) = -det (P i) (P j) (P k) := by
        simp only [W,det]
        ring
      rw [e,dvd_neg] at hc
      exact h i j k ij ik jk hc
    apply H.strip b c
    intro i
    simp only [W,z,Int.cast_sub,Int.cast_mul,ZMod.intCast_zmod_cast]
    exact r i

theorem strips [Fintype I] (a : Avoid (p*p) P) (hp : 3 ≤ p) (O : ZMod p × ZMod p)
    (d : Option (ZMod p)) : (cut (red p P) O d).card ≤ p+1 := by
  let S := cut (red p P) O d
  have b := a.restrict (fun i : S => i.val) Subtype.val_injective
  have e := strip_line b hp d (intercept d O) (fun i =>
    (mem_cut (v:=red p P) (i:=i.val)).mp i.property)
  exact (Fintype.card_coe S).symm.le.trans e

theorem isolate_sq [Fintype I] (a : Avoid (p*p) P) {i j : I}
    (ij : i ≠ j) (same : red p P i = red p P j) :
    ∃ d, (cut (red p P) (red p P i) d).card ≤ 2 := by
  obtain ⟨x,hx⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (P i).1 (P j).1 p).mp
    (congrArg Prod.fst same)
  obtain ⟨y,hy⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (P i).2 (P j).2 p).mp
    (congrArg Prod.snd same)
  let T := ((x:ZMod p),(y:ZMod p))
  let d := Oval.dir (0,0) T
  refine ⟨d,?_⟩
  have sub : cut (red p P) (red p P i) d ⊆ {i,j} := by
    intro k hk
    by_contra bad
    simp only [mem_insert,mem_singleton,not_or] at bad
    have e := mem_cut.mp hk
    have h1 := Oval.dir_spec ((0,0) : ZMod p × ZMod p) T
    change intercept d (0,0) = intercept d T at h1
    apply a i j k ij (Ne.symm bad.1) (Ne.symm bad.2)
    have r : (p:ℤ) ∣ x*((P k).2-(P i).2) - y*((P k).1-(P i).1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub,Int.cast_mul]
      clear_value d
      cases d with
      | none =>
        simp only [intercept,T,red] at e h1
        rw [← h1,e]
        ring
      | some t =>
        simp only [intercept,T,red] at e h1
        linear_combination (x:ZMod p)*e + (((P k).1:ZMod p)-(P i).1)*h1
    unfold det
    rw [hx,hy,Nat.cast_mul,mul_assoc,mul_assoc,← mul_sub]
    exact mul_dvd_mul_left _ r
  exact (card_le_card sub).trans (by simp [ij])

theorem square_collision [Fintype I] (a : Avoid (p*p) P) (hp : 3 ≤ p)
    {i j : I} (ij : i ≠ j) (same : red p P i = red p P j) :
    Fintype.card I + p ≤ p*p+2 := by
  obtain ⟨d,hd⟩ := isolate_sq a ij same
  have e := pencil_two (strips a hp (red p P i)) ij same d hd
  rw [ZMod.card,Nat.mul_add,Nat.mul_one] at e
  omega

omit [Fact p.Prime] in
theorem odd_square (hp : p.Prime) (h : 3 ≤ p) : Limit (p*p) (p*p) := by
  letI : Fact p.Prime := ⟨hp⟩
  intro I _ P a
  by_cases inj : Function.Injective (red p P)
  · simpa only [Fintype.card_prod,ZMod.card] using Fintype.card_le_of_injective _ inj
  rw [Function.Injective] at inj
  push_neg at inj
  obtain ⟨i,j,e,ne⟩ := inj
  have := square_collision a h ne e
  omega

end LatticeAreas
