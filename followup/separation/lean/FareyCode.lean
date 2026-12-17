import FareyBase
import Mathlib.Data.Int.GCD

noncomputable section
open Finset
open scoped Classical
namespace Separation
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-! Every ordered collinear triple of distinct board points has a reduced
integer direction, a reduced pair of parameters and a positive scale. -/

abbrev Board := Finset Vec

def grid (n : ℕ) : Board := Ico (0:ℤ) n ×ˢ Ico (0:ℤ) n

theorem grid_card (n : ℕ) : (grid n).card = n*n := by
  simp [grid, card_product, Int.card_Ico]

def times (a : ℤ) (v : Vec) : Vec := (a*v.1,a*v.2)

theorem times_height (a : ℤ) (v : Vec) :
    height (times a v) = a.natAbs * height v := by
  simp only [height, times, Int.natAbs_mul]
  rcases le_total v.1.natAbs v.2.natAbs with e | e
  · rw [max_eq_right e,max_eq_right (Nat.mul_le_mul_left _ e)]
  · rw [max_eq_left e,max_eq_left (Nat.mul_le_mul_left _ e)]

theorem diff_height {p q : Vec} {n : ℕ} (hp : p ∈ grid n) (hq : q ∈ grid n) :
    height (q-p) ≤ n := by
  simp only [grid, mem_product, mem_Ico] at hp hq
  simp only [height, Prod.fst_sub, Prod.snd_sub]
  omega

theorem split_vec {v : Vec} (hv : v ≠ 0) :
    ∃ (w : Vec) (k : ℕ), primitive w ∧ 0 < height w ∧ 0 < k ∧
    v = times k w := by
  have hp : 0 < Int.gcd v.1 v.2 := by
    apply Nat.pos_of_ne_zero
    rw [Ne,Int.gcd_eq_zero_iff]
    exact fun h => hv (Prod.ext h.1 h.2)
  obtain ⟨k,a,b,hk,hg,hx,hy⟩ := Int.exists_gcd_one' hp
  refine ⟨(a,b),k,?_,?_,hk,?_⟩
  · refine ⟨Int.gcdA a b,Int.gcdB a b,?_⟩
    have e := Int.gcd_eq_gcd_ab a b
    rw [hg] at e
    change Int.gcdA a b * a + Int.gcdB a b * b = 1
    simpa only [Nat.cast_one, mul_comm a, mul_comm b] using e.symm
  · have e : ¬(a = 0 ∧ b = 0) := fun h => by
      have j := Int.gcd_eq_zero_iff.mpr h
      omega
    change 0 < max a.natAbs b.natAbs
    omega
  · exact Prod.ext (hx.trans (mul_comm _ _)) (hy.trans (mul_comm _ _))

theorem on_ray {v w : Vec} (hv : primitive v) (hd : det v w = 0) :
    ∃ t : ℤ, w = times t v := by
  obtain ⟨a,b,e⟩ := hv
  refine ⟨a*w.1+b*w.2,Prod.ext ?_ ?_⟩
  · change w.1 = (a*w.1+b*w.2)*v.1
    unfold det at hd
    linear_combination -w.1*e - b*hd
  · change w.2 = (a*w.1+b*w.2)*v.2
    unfold det at hd
    linear_combination -w.2*e + a*hd

structure Code where
  v : Vec
  u : Vec
  k : ℕ

def first (c : Code) := times (c.u.1 * c.k) c.v
def last (c : Code) := times (c.u.2 * c.k) c.v
def sites (p : Vec) (c : Code) : Board := {p,p+first c,p+last c}

def Good (n : ℕ) (c : Code) : Prop :=
  primitive c.v ∧ primitive c.u ∧ 0 < height c.v ∧ 0 < height c.u ∧
    0 < c.k ∧ c.k * (height c.v * height c.u) ≤ n

theorem distances (c : Code) :
    max (height (first c)) (height (last c)) = c.k*(height c.v*height c.u) := by
  simp only [first, last, times_height, Int.natAbs_mul, Int.natAbs_natCast]
  rcases le_total c.u.1.natAbs c.u.2.natAbs with e | e
  · have h : height c.u = c.u.2.natAbs := max_eq_right e
    rw [h,max_eq_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e))]
    ring
  · have h : height c.u = c.u.1.natAbs := max_eq_left e
    rw [h,max_eq_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e))]
    ring

theorem code_of_collinear {n : ℕ} {p q r : Vec}
    (hp : p ∈ grid n) (hq : q ∈ grid n) (hr : r ∈ grid n)
    (hne : p ≠ q) (h : det (q-p) (r-p) = 0) :
    ∃ c : Code, Good n c ∧ q = p + first c ∧ r = p + last c := by
  obtain ⟨v,k,pv,av,ak,hqv⟩ := split_vec (show q-p ≠ 0 by
    exact sub_ne_zero.mpr hne.symm)
  have dz : det v (r-p) = 0 := by
    rw [hqv] at h
    have e : (k:ℤ) * det v (r-p) = 0 := by
      simpa only [det,times,mul_sub,mul_assoc] using h
    exact (mul_eq_zero.mp e).resolve_left (by omega)
  obtain ⟨t,hrv⟩ := on_ray pv dz
  obtain ⟨u,d,pu,au,ad,hkt⟩ := split_vec (show ((k:ℤ),t) ≠ (0:Vec) from
    fun hz => (show (k:ℤ) ≠ 0 by omega) (congrArg Prod.fst hz))
  have hk : (k:ℤ) = (d:ℤ)*u.1 := congrArg Prod.fst hkt
  have ht : t = (d:ℤ)*u.2 := congrArg Prod.snd hkt
  let c : Code := ⟨v,u,d⟩
  have eq : q-p = first c := by
    change q-p = times (u.1*d) v
    rw [hqv,hk,mul_comm _ u.1]
  have er : r-p = last c := by
    change r-p = times (u.2*d) v
    rw [hrv,ht,mul_comm _ u.2]
  refine ⟨c,⟨pv,pu,av,au,ad,?_⟩,?_,?_⟩
  · change c.k*(height c.v*height c.u) ≤ n
    rw [← distances,← eq,← er]
    exact max_le (diff_height hp hq) (diff_height hp hr)
  · rw [← eq,add_sub_cancel]
  · rw [← er,add_sub_cancel]

theorem coded_det (p : Vec) (c : Code) :
    det ((p + first c)-p) ((p + last c)-p) = 0 := by
  simp only [add_sub_cancel_left, det, first, last, times]
  ring

end Separation
