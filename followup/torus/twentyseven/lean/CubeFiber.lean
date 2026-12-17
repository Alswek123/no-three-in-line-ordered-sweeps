import CubeField
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {I A : Type} [DecidableEq A] {s : Finset I} {p q r : I} {n : ℕ}

def box (s : Finset I) (f : I → A) (a : A) : Finset I := s.filter (fun p => f p = a)

@[simp] theorem in_box {f : I → A} {a : A} : p ∈ box s f a ↔ p ∈ s ∧ f p = a := by
  simp [box]
theorem box_sub (s : Finset I) (f : I → A) (a : A) : box s f a ⊆ s :=
  fun _ h => (in_box.mp h).1
theorem box_sum [Fintype A] (s : Finset I) (f : I → A) :
    ∑ v, (box s f v).card = s.card := by
  exact (card_eq_sum_card_fiberwise (f := f) (t:=univ) (s:=s) (fun _ _ => mem_univ _)).symm

theorem box_bound [Fintype A] {f : I → A} (h : ∀ v, (box s f v).card ≤ n) :
    s.card ≤ Fintype.card A * n := by
  rw [← box_sum s f]
  simpa using sum_le_sum (s:=univ) (fun v _ => h v)

theorem box_inj {f : I → A} (h : ∀ p ∈ s, ∀ q ∈ s, f p = f q → p = q) (v : A) :
    (box s f v).card ≤ 1 := by
  apply card_le_one.mpr
  simp only [in_box]
  rintro p ⟨hp,e⟩ q ⟨hq,e'⟩
  exact h _ hp _ hq (e.trans e'.symm)

theorem sure {f : I → A} (hp : p ∈ s) : p ∈ box s f (f p) := in_box.mpr ⟨hp,rfl⟩

theorem saturated [Fintype A] {f : I → A} (h : ∀ v, (box s f v).card ≤ n)
    (e : Fintype.card A * n = s.card) (v : A) : (box s f v).card = n := by
  by_contra hn
  have t : ∑ x, (box s f x).card < ∑ _ : A, n :=
    sum_lt_sum (fun x _ => h x) ⟨v,mem_univ _,lt_of_le_of_ne (h v) hn⟩
  rw [box_sum,sum_const,card_univ,smul_eq_mul,e] at t
  exact lt_irrefl _ t

theorem dbl (hp : p ∈ s) (hq : q ∈ s) (e : p ≠ q) : 2 ≤ s.card := one_lt_card.mpr ⟨p,hp,q,hq,e⟩
theorem triple (hp : p ∈ s) (hq : q ∈ s) (hr : r ∈ s) (i : p ≠ q) (j : p ≠ r)
    (k : q ≠ r) : 3 ≤ s.card := two_lt_card_iff.mpr ⟨p,q,r,hp,hq,hr,i,j,k⟩

theorem line_sum {f : I → J → F} (v : J → F)
    (h : ∀ p ∈ s, ∃! d, f p d = v d) :
    (∑ d, (box s (fun p => f p d) (v d)).card) = s.card := by
  have t (p : I) (hp : p ∈ s) : (∑ d, if f p d = v d then 1 else 0 : ℕ) = 1 := by
    obtain ⟨d,hd,hu⟩ := h p hp
    have e (d' : J) : f p d' = v d' ↔ d' = d := ⟨hu d',fun x => x.symm ▸ hd⟩
    simp [e]
  have g := sum_congr (rfl : s = s) t
  rw [sum_comm] at g
  simpa only [box,sum_boole,Nat.cast_id,sum_const,smul_eq_mul,mul_one] using g

theorem add_sum {f g : I → F} {x y : F} (h : ∀ p ∈ s, f p ≠ x) :
    ∑ t, (box s (fun p => g p-t*f p) (y-t*x)).card = s.card := by
  have t (p : I) (hp : p ∈ s) : (∑ t, if g p - t*f p = y-t*x then 1 else 0 : ℕ) = 1 := by
    have e (z : F) : g p-z*f p = y-z*x ↔ z = (g p-y)/(f p-x) := by
      rw [eq_div_iff (sub_ne_zero.mpr (h p hp))]
      constructor <;> intro he <;> linear_combination -he
    simp [e]
  have w := sum_congr (rfl : s = s) t
  rw [sum_comm] at w
  simpa only [box,sum_boole,Nat.cast_id,sum_const,smul_eq_mul,mul_one] using w

theorem planar {X Y : I → F}
    (h : ∀ t z, (box s (fun p => Y p-t*X p) z).card ≤ 2)
    (hv : ∀ x, (box s X x).card ≤ 2) :
    s.card ≤ 4 := by
  suffices key : ∀ x, 0 < (box s X x).card → s.card ≤ (box s X x).card + 3 by
    have e := box_sum s X
    rw [fsum] at e
    have k := key 0
    have l := key 1
    have m := key (-1)
    have a := hv 0
    have b := hv 1
    have c := hv (-1)
    omega
  intro x hx
  obtain ⟨p,hp⟩ := card_pos.mp hx
  obtain ⟨hps,rfl⟩ := in_box.mp hp
  let u := s.filter (fun q => X q ≠ X p)
  have g : u.card + (box s X (X p)).card = s.card := by
    rw [add_comm]
    exact filter_card_add_filter_neg_card_eq_card (s:=s) (fun q => X q = X p)
  have a := add_sum (s:=u) (f:=X) (g:=Y) (x:=X p) (y:=Y p) (fun q hq => (mem_filter.mp hq).2)
  have b (t : F) : (box u (fun q => Y q-t*X q) (Y p-t*X p)).card ≤ 1 := by
    let w := box s (fun q => Y q-t*X q) (Y p-t*X p)
    have sub : box u (fun q => Y q-t*X q) (Y p-t*X p) ⊆ w.erase p := by
      intro q hq
      obtain ⟨hq,e⟩ := in_box.mp hq
      obtain ⟨hq,hx⟩ := mem_filter.mp hq
      exact mem_erase.mpr ⟨ne_of_apply_ne X hx,in_box.mpr ⟨hq,e⟩⟩
    have h1 := card_le_card sub
    have h2 : w.card ≤ 2 := h _ _
    have h3 : p ∈ w := in_box.mpr ⟨hps,rfl⟩
    rw [card_erase_of_mem h3] at h1
    omega
  have l := sum_le_sum (s:=univ) (fun t _ => b t)
  rw [a,sum_const,card_univ,fCard,smul_eq_mul] at l
  omega

end Cube27
