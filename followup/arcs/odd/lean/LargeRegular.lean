import LargeOrdinaryRoot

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

def sing (r : Bi K) := Q.hits fun w => Thick w 2 r ∧ value w Q.u ≠ 0
def fall (P : Pencil ι K) (r : Bi K) :=
  univ.filter (fun i => (r.eval (P.L.line i)).natDegree ≠ td r)

def regular (r : Bi K) := Q.good \ (Q.common r ∪ Q.sing r ∪ fall P r)

variable {r v : Bi K}

theorem sing_count [IsAlgClosed K] (e : Q.g = r*v^2) (sr : Squarefree r)
    (hr : 0 < td r) : 2*(Q.sing r).card ≤ td r*(td r-1) := by
  obtain ⟨s,hs,h⟩ := Q.hit_cover (fun w => Thick w 2 r ∧ value w Q.u ≠ 0)
  have hn : ¬IsUnit r := fun u => hr.ne' (degree_unit u)
  have p := polar_bound sr hn s (fun _ => 2) (fun w hw => (hs w hw).1)
  refine (Nat.mul_le_mul_left 2 h).trans (le_trans ?_ p)
  rw [mul_sum]
  apply sum_le_sum
  intro w hw
  have t := Q.atMost w
  by_cases hh : (Q.atPoint w).Nonempty
  · obtain ⟨i,hi⟩ := hh
    obtain ⟨gi,wi⟩ := mem_inter.mp hi
    have he := (Q.regular_root e gi wi (thick_one.mp ((hs w hw).1.weaken
      (by decide : 1 ≤ 2))) (hs w hw).2).1
    change 2 * _ ≤ 2*(2-1)
    omega
  rw [not_nonempty_iff_eq_empty.mp hh,card_empty,mul_zero]
  exact Nat.zero_le _

theorem reg_count [IsAlgClosed K] (e : Q.g = r*v^2) (sr : Squarefree r)
    (hr : 0 < td r) :
    2 * Fintype.card ι ≤ 2*(Q.regular r).card +
      2*(2*a+2) + 4*td r*(4*a) + td r*(td r-1) := by
  have dg : r ∣ Q.g := ⟨_,e⟩
  have dr := degree_dvd dg Q.gn
  have hz := Q.gd
  have hu := Q.ud
  have h1 : (Q.common r).card ≤ 2*td r*(4*a) :=
    (Q.hit_common sr.ne_zero (Q.cop.of_dvd_left dg)).trans (Nat.mul_le_mul_left _ (by omega))
  have h2 := Q.sing_count e sr hr
  have h3 : (fall P r).card ≤ td r := drop_lines P.L r
  have h4 := card_union_le (Q.common r) (Q.sing r)
  have h5 := card_union_le (Q.common r ∪ Q.sing r) (fall P r)
  have h6 : Q.good.card ≤ (Q.regular r).card + (Q.common r ∪ Q.sing r ∪ fall P r).card :=
    card_le_card_sdiff_add_card
  have := Q.count
  nlinarith

theorem reg_info (e : Q.g = r*v^2) (hi : i ∈ Q.regular r) :
    (r.eval (P.L.line i)).natDegree = td r ∧
    ∀ x, (r.eval (P.L.line i)).eval x = 0 →
      (X-C x)^2 ∣ r.eval (P.L.line i) ∧ ¬(X-C x)^3 ∣ r.eval (P.L.line i) ∧
      ((partY r).eval (P.L.line i)).eval x ≠ 0 := by
  obtain ⟨gi,hh⟩ := mem_sdiff.mp hi
  rw [mem_union,mem_union,not_or,not_or] at hh
  refine ⟨by_contra fun hn => hh.2 (mem_filter.mpr ⟨mem_univ _,hn⟩),?_⟩
  intro x hx
  let w := P.mark i x
  have hw : i ∈ P.through w := P.through_iff.mpr rfl
  have rw' : value w r = 0 := by rw [← on_path (b:=P.L.line i) (z:=w) rfl];exact hx
  have un : value w Q.u ≠ 0 := fun t => hh.1.1 (mem_filter.mpr ⟨gi,w,hw,rw',t⟩)
  have ns : ¬Thick w 2 r := fun t => hh.1.2 (mem_filter.mpr ⟨gi,w,hw,t,un⟩)
  obtain ⟨_,hd,hn⟩ := Q.regular_root e gi hw rw' un
  exact ⟨hd,hn,transverse (w:=w) (b:=P.L.line i) rfl hd ns⟩

end Pair

end Larger

end OddSecants
