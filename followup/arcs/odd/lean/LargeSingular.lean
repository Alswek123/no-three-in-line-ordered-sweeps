import LargeFactors

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {ι : Type*} [Fintype ι] {P : Pencil ι K} {B : Finset K}
variable {a : ℕ} {i j : ι} {w : K × K} {x : K}

namespace Pair
variable (Q : Pair P B a)

theorem hit_singular [IsAlgClosed K] {d : Bi K} (hd : RadicalOf (Q.z*Q.u) d) :
    2*(Q.hits (fun w => Thick w 2 d)).card ≤ 3*(4*a)*(4*a-1) := by
  obtain ⟨s,hs,h⟩ := Q.hit_cover (fun w => Thick w 2 d)
  rcases s.eq_empty_or_nonempty with e|⟨y,hy⟩
  · rw [e,sum_empty] at h;omega
  have dn := no_unit (hs y hy) (by decide)
  have nz := mul_ne_zero Q.zn Q.un
  obtain ⟨c,hc,cop⟩ := polar_exists hd.sq dn nz hd.prime hd.dvd
  let m w := max 2 (Q.orderAt w)
  have hu : ∀ w ∈ s,Thick w (m w) (Q.z*Q.u) := by
    intro w hw
    rcases le_total 2 (Q.orderAt w) with e|e
    · rw [show m w = Q.orderAt w from max_eq_right e]
      exact (Q.orderU w).mul_left _
    rw [show m w = 2 from max_eq_left e]
    exact (hs w hw).dvd hd.dvd
  have e := bezout s m (fun _ => 1) nz hc cop hu (fun w hw => (hs w hw).polar_mem c)
  simp only [mul_one] at e
  have u : td (Q.z*Q.u) ≤ 4*a := by rw [td_mul Q.zn Q.un,add_comm];exact Q.ud
  have v : td (polar d c) ≤ 4*a-1 :=
    (polar_degree ..).trans (Nat.sub_le_sub_right ((degree_dvd hd.dvd nz).trans u) _)
  rw [mul_assoc 3]
  refine (Nat.mul_le_mul_left 2 h).trans (le_trans ?_
    (Nat.mul_le_mul_left 3 (e.trans (Nat.mul_le_mul u v))))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro w _
  have := Q.atMost w
  unfold m orderAt
  omega

theorem thick_pair (P : Pencil ι K) {r : Bi K} (h : 2 ≤ P.wt w)
    (d : ∀ i ∈ P.through w, (X-C w.1)^2 ∣ r.eval (P.L.line i)) :
    Thick w 2 r := by
  obtain ⟨s,hs,e⟩ := exists_subset_card_eq (s:=P.through w) h
  intro b hb
  rw [← e]
  apply P.propagate s (fun i hi => P.through_iff.mp (hs hi)) _ hb
  intro i hi
  rw [e];exact d i (hs hi)

theorem inactive_line {d : Bi K} (hd : RadicalOf (Q.z*Q.u) d) (hi : i ∉ Q.good) :
    d.eval (P.L.line i) = 0 := by
  have e : Q.z.eval (P.L.line i) = 0 := by
    by_contra hn
    exact hi (mem_filter.mpr ⟨mem_univ _,hn⟩)
  exact dvd_iff_isRoot.mp (hd.prime _ (prime_X_sub_C _)
    (dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr e) _))

end Pair

end Larger

end OddSecants
