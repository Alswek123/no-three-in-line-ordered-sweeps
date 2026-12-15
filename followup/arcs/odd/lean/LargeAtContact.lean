import LargeForced

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {p : Bi K} {w : K × K} {x : K}

theorem split_at {d : ℕ} (h : td p ≤ d+1) (w : K × K) :
    ∃ v : Bi K,td v ≤ d ∧ p = C (p.eval (lineAt w)) + (X-C (lineAt w)) * v := by
  obtain ⟨v,hv⟩ := X_sub_C_dvd_sub_C_eval (a:=lineAt w) (p:=p)
  refine ⟨v,?_,by rw [← hv];abel⟩
  by_cases hn : v=0
  · simp [hn]
  have hu : td (C (p.eval (lineAt w))) ≤ d+1 := by
    rw [td_C]
    exact (td_eval (lineAt_small w)).trans h
  have ht := (td_sub_le _ _).trans (max_le h hu)
  rw [hv,td_mul (X_sub_C_ne_zero _) hn] at ht
  have t : (X-C (lineAt w) : Bi K).natDegree = 1 := natDegree_X_sub_C _
  have := y_degree (X-C (lineAt w))
  omega

/-- Center coordinates at a specified ordinary contact, with its tangent as
the horizontal axis. This gives two explicit nonzero coefficients. -/
theorem contact_form (h : td p = 2) (ht : Touch p w x) :
    ∃ a b c d : K, a ≠ 0 ∧ d ≠ 0 ∧
      ∀ l : K[X], p.eval l = C a * (X-C x)^2 + (l-lineAt w) *
      (C b * (X-C x)+C d + C c * (l-lineAt w)) := by
  obtain ⟨q,hd,hq⟩ := split_at (d:=1) h.le w
  obtain ⟨t,hf,he⟩ := split_at (d:=0) hd w
  obtain ⟨a,ha⟩ := line_power ((td_eval (lineAt_small w)).trans h.le) ht.two
  have na : a ≠ 0 := fun e => ht.ne (by rw [ha,e,map_zero,zero_mul])
  let b := (q.eval (lineAt w)).coeff 1
  let d := (q.eval (lineAt w)).eval x
  have e : q.eval (lineAt w) = C b*(X-C x)+C d := by
    let f := q.eval (lineAt w)
    have f1 : f = C b*X+C (f.coeff 0) :=
      eq_X_add_C_of_natDegree_le_one ((td_eval (lineAt_small w)).trans hd)
    have ed : d = b*x+f.coeff 0 := by
      change f.eval x = _
      conv_lhs => rw [f1]
      simp
    rw [ed,map_add,map_mul]
    exact f1.trans (by ring)
  have nd : d ≠ 0 := by
    have u := ht.good
    rw [hq] at u
    simpa [partY,derivative_mul] using u
  let c := (t.coeff 0).coeff 0
  have et : t = cc c := const_td (Nat.eq_zero_of_le_zero hf)
  refine ⟨a,b,c,d,na,nd,?_⟩
  intro l
  rw [hq,ha,he,e,et]
  simp only [cc,eval_sub,eval_add,eval_mul,eval_X,eval_C]
  ring

end Larger

end OddSecants
