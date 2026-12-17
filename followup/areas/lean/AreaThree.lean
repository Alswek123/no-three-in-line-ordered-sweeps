import AreaLocal

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

variable [Fintype I] [Field F] [Fintype F]

omit [Fintype F] in
theorem slice_cap [Field K] {w : I → K × K} {v : I → F × F}
    (h : Separated w v) (l : AffLine K) :
    Cap (fun i : affThrough w l => v i.val) := by
  intro i j k ij ik jk
  exact h i.val j.val k.val (Subtype.val_injective.ne ij) (Subtype.val_injective.ne ik)
    (Subtype.val_injective.ne jk) (det_line (v:=w) (l:=l) (i:=i.val) (j:=j.val) (k:=k.val)
      (mem_aff.mp i.property) (mem_aff.mp j.property) (mem_aff.mp k.property))

theorem slice_bound [Field K] {w : I → K × K} {v : I → F × F}
    (h : Separated w v) (odd : Odd (Fintype.card F)) (l : AffLine K) :
    (affThrough w l).card ≤ Fintype.card F + 1 := by
  simpa only [Fintype.card_coe] using (slice_cap h l).bound odd

omit [Field F] [Fintype F] in
theorem clean_energy {v : I → F × F} (inj : Function.Injective v) :
    energy v = Fintype.card I := by
  simp only [energy,inj.eq_iff]
  simp

theorem triple_obstruction [Field K] [Fintype K] {w : I → K × K} {v : I → F × F}
    (h : Separated w v) (p3 : Fintype.card K = 3)
    (q5 : 5 ≤ Fintype.card F) (oq : Odd (Fintype.card F))
    (n : Fintype.card I = 3*Fintype.card F+1) : False := by
  have a (l : AffLine F) : (affThrough v l).card ≤ 4 := by
    simpa only [p3] using slice_bound h.symm (by rw [p3];exact ⟨1,rfl⟩) l
  have one := few_twos a n.ge
  have lo := many_twos w (charge_twos h.isolates one)
  rw [Fintype.card_prod,p3] at lo
  have hi := sum_le_sum (s:=univ) (fun i _ => one i)
  rw [load2_sum,sum_const,card_univ,smul_eq_mul,mul_one] at hi
  have c : Fintype.card F = 5 := by
    obtain ⟨m,hm⟩ := oq
    omega
  have e := two_mod_three a
  rw [second_moment,first_moment,clean_energy (thin_inj a n.ge (by omega)),n,c] at e
  norm_num [Int.ModEq] at e
  omega

omit [Fintype I] [Field F] [Fintype F] in
theorem three_product (hq : q.Prime) (q5 : 5 ≤ q) : Limit (3*q) (3*q) := by
  letI : Fact q.Prime := ⟨hq⟩
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply reduce_to
  intro J _ P a hc
  have c : Nat.Coprime 3 q := (Nat.coprime_primes (by decide) hq).mpr (by omega)
  exact triple_obstruction (a.separated c) (ZMod.card 3) (by rwa [ZMod.card])
    (by rw [ZMod.card]; exact hq.odd_of_ne_two (by omega)) (by rwa [ZMod.card])

end LatticeAreas
