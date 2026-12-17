import AreaSeven

noncomputable section
open Finset CyclicTriples
open scoped Classical
namespace LatticeAreas
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 1024

variable {I K F : Type} {n m t p q : ℕ}

open Oval
variable [Fintype I] [Fintype K] [Field F] [Fintype F]
variable {w : I → K} {v : I → F × F} {A B C D : K} {i j k : I}

namespace Four
variable {f : Four w A} {b : Binary w v} {t s : F}

theorem Chart.no_hit (u : Chart f b B t) (small : (fiber w A).card ≤ 4)
    (e : w k ≠ A) (d : w k ≠ B) :
    clearOf t ((f.frame b).view (v k)) := by
  intro x hx y hy ne
  obtain ⟨i,hi,hxi⟩ := u.extra small hx
  obtain ⟨j,hj,hyj⟩ := u.extra small hy
  have ij : i ≠ j := by
    rintro rfl
    exact ne (congrArg Prod.fst (hxi.symm.trans hyj))
  have ik : i ≠ k := fun eq => d (eq ▸ hi)
  have jk : j ≠ k := fun eq => d (eq ▸ hj)
  have u1 := (f.outside (show w i ≠ A by rw [hi];exact u.ne.symm)).1
  have u2 := (f.outside (show w j ≠ A by rw [hj];exact u.ne.symm)).1
  have xne : (f.frame b).X (v i) ≠ (f.frame b).X (v j) := by
    change ((f.frame b).view (v i)).1 ≠ ((f.frame b).view (v j)).1
    rw [hxi,hyj]
    exact ne
  rw [← hxi,← hyj]
  exact (f.frame b).preserves _ _ _ (f.near b u1) (f.near b u2)
    (f.near b (f.outside e).1) xne (b.avoids _ _ _ ij ik jk (hi.trans hj.symm))

theorem Chart.compat (u : Chart f b B t) (z : Chart f b C s) (bc : B ≠ C) :
    compatible t s := by
  intro x hx
  have h := u.small z bc
  obtain ⟨i,hi,e⟩ := z.extra h hx
  rw [← e]
  exact u.no_hit h (by rw [hi];exact z.ne.symm) (by rw [hi];exact bc.symm)
end Four

theorem Binary.obstruct (b : Binary w v) :
    ∃ t s : F, t ≠ 0 ∧ t ≠ 1 ∧ s ≠ 0 ∧ s ≠ 1 ∧ t ≠ s ∧
      compatible t s ∧ compatible s t ∧
      (∃ P : F × F, legal P ∧ clearOf t P ∧ clearOf s P) ∧
      Fintype.card F ≤ 7 := by
  obtain ⟨a,c,d,e,ac,ad,ae,cd,ce,de,sa,sc,sd,_⟩ := b.sizes
  obtain ⟨f⟩ := four_exists (A:=a) (w:=w) (by have := b.big;omega)
  obtain ⟨k,hk⟩ := Four.other b e
  have q := b.odd
  obtain ⟨r,hr⟩ := q
  obtain ⟨t,u⟩ := f.chart b ac (by rw [group_card w ac,sa,sc];omega)
  obtain ⟨s,z⟩ := f.chart b ad (by rw [group_card w ad,sa,sd];omega)
  have sm := u.small z cd
  have ka : w k ≠ a := by rw [hk];exact ae.symm
  have kc : w k ≠ c := by rw [hk];exact ce.symm
  have kd : w k ≠ d := by rw [hk];exact de.symm
  exact ⟨t,s,u.pos,u.n1,z.pos,z.n1,u.distinct z cd,u.compat z cd,z.compat u cd.symm,
    ⟨_,f.legal_at b (f.outside ka),u.no_hit sm ka kc,z.no_hit sm ka kd⟩,by omega⟩

omit [Fintype I] [Fintype K] [Fintype F] [Field F] in
theorem two_product (hq : q.Prime) (q7 : 7 ≤ q) : Limit (2*q) (2*q) := by
  letI : Fact q.Prime := ⟨hq⟩
  have co := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  apply reduce_to
  intro J _ P a n
  have b : Binary (red 2 P) (red q P) := by
    refine ⟨by rw [Fintype.card_prod,ZMod.card],by rw [ZMod.card];exact hq.odd_of_ne_two (by omega),
      by rwa [ZMod.card],by rwa [ZMod.card],?_⟩
    intro x y z xy xz yz e
    exact a.separated co _ _ _ xy xz yz (by simp [det,e])
  obtain ⟨t,s,t0,t1,s0,s1,ts,c,d,⟨r,h,k,u⟩,sz⟩ := b.obstruct
  rw [ZMod.card] at sz
  have eq : q = 7 := by omega
  subst q
  exact Seven.impossible t0 t1 s0 s1 ts c d h k u

end LatticeAreas
