import LargePolar

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {p q : Bi K} {z : K × K}

@[simp] theorem valcc (z : K × K) (c : K) : value z (cc c) = c := by simp [value,cc]
@[simp] theorem valx (z : K × K) : value z (xx K) = z.1 := by simp [value,xx]
@[simp] theorem valy (z : K × K) : value z (yy K) = z.2 := by simp [value,yy]

theorem valmap (x y : K) (p : Bi K) : (p.map (evalRingHom x)).eval y = value (x,y) p := by
  have eq : (evalRingHom y).comp (mapRingHom (evalRingHom x)) = value (x,y) := by
    refine hom_ext (fun c => ?_) ?_ ?_ <;> simp [value,cc,xx,yy]
  exact DFunLike.congr_fun eq p

theorem finite_common [Infinite K] (hp : p ≠ 0) (hq : q ≠ 0)
    (cop : IsRelPrime p q) :
    {z | value z p = 0 ∧ value z q = 0}.Finite := by
  by_contra h
  obtain ⟨s,hsub,hs⟩ := Set.Infinite.exists_subset_card_eq h (td p * td q+1)
  have t := bezout s (fun _ => 1) (fun _ => 1) hp hq cop
    (fun z hz => thick_one.mpr (hsub hz).1) (fun z hz => thick_one.mpr (hsub hz).2)
  simp [hs] at t

theorem infinite_zeros [IsAlgClosed K] (hp : p ≠ 0) (hu : ¬IsUnit p) :
    {z | value z p = 0}.Infinite := by
  intro h
  let s := h.toFinset
  by_cases d : p.natDegree = 0
  · have e := eq_C_of_natDegree_eq_zero d
    have pos : 0 < (p.coeff 0).natDegree := by
      by_contra! he
      apply hu
      rw [e,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he),isUnit_C,isUnit_C,
        isUnit_iff_ne_zero]
      intro t
      apply hp
      rw [e,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero he),t,map_zero,map_zero]
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp pos).ne'
    obtain ⟨y,hy⟩ := Infinite.exists_not_mem_finset (s.image Prod.snd)
    apply hy
    refine mem_image.mpr ⟨(x,y),h.mem_toFinset.mpr ?_,rfl⟩
    change value (x,y) p = 0
    rw [e]
    simpa [value] using hx
  obtain ⟨x,hx⟩ := Infinite.exists_not_mem_finset
    (s.image Prod.fst ∪ p.leadingCoeff.roots.toFinset)
  rw [mem_union,not_or,Multiset.mem_toFinset,mem_roots (leadingCoeff_ne_zero.mpr hp)] at hx
  have hcoeff : (p.map (evalRingHom x)).coeff p.natDegree ≠ 0 := by
    rw [coeff_map,coeff_natDegree]
    exact hx.2
  have pos := lt_of_lt_of_le (Nat.pos_of_ne_zero d) (le_natDegree_of_ne_zero hcoeff)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root _ (natDegree_pos_iff_degree_pos.mp pos).ne'
  apply hx.1
  refine mem_image.mpr ⟨(x,y),h.mem_toFinset.mpr ?_,rfl⟩
  change value (x,y) p = 0
  rw [← valmap]
  exact hy

theorem prime_vanish [IsAlgClosed K] (hp : Prime p)
    (h : ∀ z, value z p = 0 → value z q = 0) : p ∣ q := by
  by_contra hn
  have hq : q ≠ 0 := fun he => hn (he ▸ dvd_zero _)
  apply infinite_zeros hp.ne_zero hp.not_unit
  exact (finite_common hp.ne_zero hq (hp.irreducible.isRelPrime_iff_not_dvd.mpr hn)).subset
    (fun z hz => ⟨hz,h z hz⟩)

theorem prime_through (hp : p ≠ 0) (h : value z p = 0) :
    ∃ r, Prime r ∧ r ∣ p ∧ value z r = 0 := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => contradiction
  | h₂ p u => exact ((u.map (value z)).ne_zero h).elim
  | h₃ p r np hr ih =>
    rw [map_mul,mul_eq_zero] at h
    rcases h with h|h
    · exact ⟨r,hr,dvd_mul_right ..,h⟩
    obtain ⟨a,ha,hd,hz⟩ := ih np h
    exact ⟨a,ha,dvd_mul_of_dvd_right hd _,hz⟩

end Larger

end OddSecants
