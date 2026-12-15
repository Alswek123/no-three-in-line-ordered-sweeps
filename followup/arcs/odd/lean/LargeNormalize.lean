import LargeRotate

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {F ι : Type*} [Field F] [Fintype F] [Fintype ι]

theorem to_parabola {a : ℕ} (ha : 1 ≤ a) (hq : RangeQ a (Fintype.card F))
    (ho : Odd (Fintype.card F)) (v : ι → F × F) (hv : Function.Injective v)
    (hm : Fintype.card ι = Fintype.card F+1+a)
    (hs : (affOdd v).card ≤ target a (Fintype.card F)) :
    ∃ (T : Projectivity F) (S : Finset ι), Fintype.card ι ≤ S.card + (18*a+3) ∧
      ∀ i ∈ S, T.act (.inl (v i)) ∈ conic F := by
  obtain ⟨small,S,hS,w,A,B,C,D,E,nz,h⟩ := nearly_conic ha hq ho v hv hm hs
  obtain ⟨d,e,hd⟩ := axes nz
  obtain ⟨u,b,c,he⟩ := quad_axes A B C D E d e
  have t (i) (hi : i ∈ S) :
      let x := (v i).1-w.1
      let y := (v i).2-w.2
      u * (ux d e x y)^2 + ux D E x y * (b*ux d e x y+c*ux D E x y+(d*E-e*D)^2) = 0 := by
    dsimp
    rw [← he,h _ hi,mul_zero]
  have hn := pow_ne_zero 2 hd
  have big : 2*(4*a+2) < S.card := by unfold RangeQ at hq;omega
  have hu := first_nonzero (w:=w) small big nz hn t
  exact ⟨rotate w b c hd hu hn,S,hS,fun i hi => rotate_inc w hd hu hn _ (t i hi)⟩

theorem has_gap {a : ℕ} (hq : RangeQ a (Fintype.card F))
    (S : Finset (PG F)) (sz : S.card = Fintype.card F+1+a)
    (ho : (oddSecants S).card ≤ target a (Fintype.card F)) :
    ∃ l, multiplicity S l = 0 := by
  by_contra! all
  have e : 2 * Fintype.card (PG F) ≤ (∑ l,multiplicity S l) + (oddSecants S).card := by
    rw [oddSecants,card_filter,← sum_add_distrib]
    refine le_trans (b := ∑ _ : PG F,(2:ℕ)) (by simp [mul_comm]) ?_
    apply sum_le_sum
    intro l _
    have pos := all l
    by_cases h : multiplicity S l = 1
    · simp [h]
    omega
  rw [pg_card] at e
  have b := total_bound S
  rw [sz] at b
  have he := target_eq hq
  have f : 2*a+4 ≤ Fintype.card F := by unfold RangeQ at hq;omega
  have := Nat.mul_le_mul_right (Fintype.card F+1) f
  nlinarith

end Larger

end OddSecants
