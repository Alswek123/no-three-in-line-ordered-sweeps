import LargeFlat

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {x : K} {w : K × K} {p B : Bi K} {n : ℕ}

/-- A branch of the tangent image through w has direction the pencil through
the point of contact. -/
theorem Touch.direction [IsAlgClosed K] (h2 : (2:K) ≠ 0)
    (ht : Touch p w x) (ha : Almost (tangents p) B) (h : Thick w n B) :
    (X-C w.1)^(n+1) ∣ B.eval ((fan w).line (-x)) := by
  obtain ⟨y,hy,hp⟩ := lift_path ht.two ht.good n
  have hd : ((partY p).eval y).eval x ≠ 0 := by
    rw [Pencil.eval_same (same_of_dvd hy)]
    exact ht.good
  obtain ⟨u,hi,hu⟩ := inv_mod hd (n+2)
  have d2 : (X-C x)^2 ∣ (X-C x)^(n+2) := pow_dvd_pow _ (by omega)
  have hs := simple_slope h2 ht hy hu (d2.trans hi)
  have hc := cut_congr hy (d2.trans hi) (d2.trans hp) hs
  let a := u*(slopeNum p).eval y
  let b := u*(cutNum p).eval y
  let c := ((fan w).line (-x)).comp a
  have ea : a.eval x = w.1 := by
    have t := hs.eval
    rwa [eval_sub,eval_C,sub_eq_zero] at t
  have ec : c.eval x = w.2 := by unfold c;rw [eval_comp,ea,fan_through]
  have eb : b.eval x = w.2 := (same_of_dvd hc).trans ec
  have ht' : (X-C x)^(n+1) ∣ param a b B :=
    (pow_dvd_pow _ (by omega : n+1 ≤ n+2)).trans
      (num_dvd le_rfl hi (ht.vanish ha le_rfl hy hp))
  have e := dvd_sub ht' (h.param_diff ea eb ec hc)
  rw [sub_sub_cancel] at e
  unfold c at e
  rw [param_comp] at e
  exact hs.comp e

def Contacts (p : Bi K) (w : K × K) (n : ℕ) :=
  ∃ s : Finset K, n ≤ s.card ∧ ∀ x ∈ s, Touch p w x

theorem Contacts.thick [IsAlgClosed K] (h2 : (2:K) ≠ 0) (hc : Contacts p w n)
    (ha : Almost (tangents p) B) : Thick w n B := by
  obtain ⟨s,hs,ht⟩ := hc
  induction n with
  | zero => exact thick_all _ _
  | succ n ih =>
    apply thick_fan (s:=s.image Neg.neg)
    · rw [card_image_of_injective _ neg_injective]
      exact hs
    intro t h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact (ht x hx).direction h2 ha (ih (by omega))

theorem no_unit {w : K × K} {B : Bi K} (h : Thick w n B) (hn : 0 < n) :
    ¬IsUnit B := fun u => (u.map (value w)).ne_zero (thick_one.mp (h.weaken hn))

end Larger

end OddSecants
