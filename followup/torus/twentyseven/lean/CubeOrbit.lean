import CubeExact

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-- A full orbit, enumerated with the 27 standard parameters. -/
def orbit (w : Pt) (a b : ℤ) : Board :=
  univ.image fun t : Fin 27 =>
    ((w.1+(t.val:ℤ)*a)%27,(w.2+(t.val:ℤ)*b)%27)

def Bounded (S : Board) : Prop :=
  ∀ w a b, Nat.gcd (Int.gcd a b) 27 = 1 → (S ∩ orbit w a b).card ≤ 2

variable {p w : Pt} {a b : ℤ} {S : Board}

theorem proj_of_mem (h : p ∈ orbit w a b) : Projected 27 27 w a b p := by
  obtain ⟨t,_,rfl⟩ := mem_image.mp h
  exact ⟨t.val,by simp [Int.ModEq]⟩

theorem mem_of_proj (h : Projected 27 27 w a b p)
    (v : 0 ≤ p.1 ∧ p.1 < 27 ∧ 0 ≤ p.2 ∧ p.2 < 27) : p ∈ orbit w a b := by
  obtain ⟨t,hx,hy⟩ := h
  let r : Fin 27 := ⟨(t%27).toNat,by omega⟩
  have tr : (r.val:ℤ) ≡ t [ZMOD 27] := by
    change (↑(t%27).toNat : ℤ)%27=t%27
    omega
  have i := ((Int.ModEq.refl w.1).add (tr.mul_right a)).trans hx
  have j := ((Int.ModEq.refl w.2).add (tr.mul_right b)).trans hy
  refine mem_image.mpr ⟨r,mem_univ _,Prod.ext ?_ ?_⟩
  · exact i.eq.trans (Int.emod_eq_of_lt v.1 v.2.1)
  · exact j.eq.trans (Int.emod_eq_of_lt v.2.2.1 v.2.2.2)

theorem bounded_iff (v : Valid 27 27 S) : Bounded S ↔ Cap 27 27 S := by
  constructor
  · intro h
    apply cap_iff.mpr
    intro p hp q hq r hr i j k
    rintro ⟨w,a,b,g,wp,wq,wr⟩
    have e := h w a b (by rw [g];decide)
    exact Nat.not_lt_of_le e (two_lt_card_iff.mpr ⟨p,q,r,
      mem_inter.mpr ⟨hp,mem_of_proj wp (v p hp)⟩,mem_inter.mpr ⟨hq,mem_of_proj wq (v q hq)⟩,
      mem_inter.mpr ⟨hr,mem_of_proj wr (v r hr)⟩,i,j,k⟩)
  · intro h w a b _
    apply (h.sub (inter_subset_left : S ∩ orbit w a b ⊆ S)).bound
    intro p hp q hq r hr
    have g := proj_of_mem (mem_inter.mp hp).2
    exact ⟨a,b,g.difference (proj_of_mem (mem_inter.mp hq).2),
      g.difference (proj_of_mem (mem_inter.mp hr).2)⟩

/-- Largest size under the full-orbit definition in OEIS A400437. -/
theorem orbit_27 :
    (∀ S, Valid 27 27 S → Bounded S → S.card ≤ 20) ∧
    (∃ S, Valid 27 27 S ∧ Bounded S ∧ S.card = 20) := by
  obtain ⟨u,T,v,h,k⟩ := torus_27
  exact ⟨fun S hv e => u S hv ((bounded_iff hv).mp e),T,v,(bounded_iff v).mpr h,k⟩

#print axioms Cube27.orbit_27

end Cube27
