import AreaThreshold

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

/-- Every determinant contains a fixed factor. -/
def Common (d : ℕ) (P : I → Point) : Prop :=
  ∀ i j k, (d:ℤ) ∣ det (P i) (P j) (P k)

theorem line_image [Field F] (v : I → F × F) (h : ∀ i j k, det (v i) (v j) (v k) = 0) :
    ∃ d : Option F, ∃ c : F, ∀ i, intercept d (v i) = c := by
  by_cases t : ∃ i j, v i ≠ v j
  · obtain ⟨i,j,ij⟩ := t
    let d := Oval.dir (v i) (v j)
    refine ⟨d,intercept d (v i),fun k => Eq.symm ?_⟩
    rw [← Oval.det_zero]
    apply mul_left_cancel₀ (Oval.scale_ne ij)
    rw [mul_zero]
    exact (Oval.factor _ _ _).trans (h i k j)
  push_neg at t
  rcases isEmpty_or_nonempty I with e|ne
  · exact ⟨none,0,fun x => isEmptyElim x⟩
  obtain ⟨i⟩ := ne
  exact ⟨none,(v i).1,fun x => by rw [t x i];rfl⟩

theorem split_off (hp : p.Prime) (P : I → Point) (h : Common p P) :
    ∃ Q : I → Point, ∀ i j k, det (P i) (P j) (P k) = p * det (Q i) (Q j) (Q k) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hh (i j k : I) : det (red p P i) (red p P j) (red p P k) = 0 :=
    (vanishes _ _ _ _ _).mpr (h _ _ _)
  obtain ⟨d,c,e⟩ := line_image _ hh
  let z : ℤ := c.cast
  have div (f : I → ℤ) (u : ∀ i, (f i : ZMod p) = c) :
      ∃ w : I → ℤ, ∀ i, f i = (p:ℤ)*w i+z := by
    have a (i : I) : ∃ x : ℤ, f i-z = (p:ℤ)*x :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub z (f i) p).mp
        ((ZMod.intCast_zmod_cast _).trans (u i).symm)
    choose w hw using a
    exact ⟨w,fun i => sub_eq_iff_eq_add.mp (hw i)⟩
  cases d with
  | none =>
    obtain ⟨w,hw⟩ := div (fun i => (P i).1) e
    refine ⟨fun i => (w i,(P i).2),?_⟩
    intro i j k
    simp only [det,hw]
    ring
  | some t =>
    let b : ℤ := t.cast
    obtain ⟨w,hw⟩ := div (fun i => (P i).2-b*(P i).1) (by
      intro i
      rw [Int.cast_sub,Int.cast_mul,show (b:ZMod p) = t from ZMod.intCast_zmod_cast t]
      exact e i)
    have hy (i : I) : (P i).2 = (p:ℤ)*w i+z+b*(P i).1 := sub_eq_iff_eq_add.mp (hw i)
    refine ⟨fun i => ((P i).1,w i),?_⟩
    intro i j k
    simp only [det,hy]
    ring

theorem normalize (d : ℕ) (positive : 0 < d) (P : I → Point) (h : Common d P) :
    ∃ Q : I → Point, ∀ i j k, det (P i) (P j) (P k) = d * det (Q i) (Q j) (Q k) := by
  induction d using Nat.strong_induction_on generalizing P with
  | h d ih =>
    by_cases one : d=1
    · subst d;exact ⟨P,fun i j k => by simp⟩
    obtain ⟨p,hp,u,eq⟩ := Nat.exists_prime_and_dvd one
    have up : 0 < u := Nat.pos_of_mul_pos_left (eq ▸ positive : 0 < p*u)
    have lt : u < d := by
      rw [eq]
      exact (Nat.one_mul u).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt up)
    rw [eq] at h
    have h1 : Common p P := fun i j k =>
      dvd_trans (by rw [Nat.cast_mul];exact dvd_mul_right _ _) (h i j k)
    obtain ⟨R,e⟩ := split_off hp P h1
    have h2 : Common u R := by
      intro i j k
      obtain ⟨w,hw⟩ := h i j k
      rw [Nat.cast_mul,e,mul_assoc] at hw
      exact ⟨w,mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) hw⟩
    obtain ⟨Q,r⟩ := ih u lt up R h2
    exact ⟨Q,fun i j k => by rw [eq,Nat.cast_mul,e,r,mul_assoc]⟩

end LatticeAreas
