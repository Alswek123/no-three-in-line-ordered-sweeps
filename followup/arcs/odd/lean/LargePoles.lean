import LargeVertical

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {ι : Type*} [Fintype ι] {P : Pencil ι K} {B : Finset K}

theorem is_crossing (P : Pencil ι K) {i j : ι} (ne : i ≠ j) {x : K}
    (h : P.val i x = P.val j x) : x ∈ P.A := by
  obtain ⟨a,ha,e⟩ := P.meet ne
  rw [P.L.root_unique ne h e]
  exact ha

theorem D_root (P : Pencil ι K) {i : ι} {x : K} (h : (P.D i).eval x = 0) :
    3 ≤ (P.linesAt x (P.val i x)).card := by
  have hsub : P.single i ⊆ P.A := filter_subset ..
  have f : sepPoly (P.A \ P.single i) * P.T i = sepPoly P.A := prod_sdiff hsub
  have e := P.identity i
  rw [← f,mul_right_comm _ (P.T i)] at e
  have r := congrArg (eval x) (mul_right_cancel₀ (P.T_ne i) e)
  rw [Pencil.H,eval_prod,eval_mul,h,mul_zero,prod_eq_zero_iff] at r
  obtain ⟨j,hj,he⟩ := r
  have ne := (mem_erase.mp hj).1.symm
  rw [eval_sub,sub_eq_zero] at he
  have s := P.two ne he
  by_contra! t
  exact P.ordinary_D ne (is_crossing P ne he) he (by omega) h

theorem coprime_sep {i : ι} (h : B ⊆ P.single i) : IsCoprime (sepPoly B) (P.D i) := by
  apply IsCoprime.prod_left
  intro x hx
  apply root_coprime
  intro e
  have t := D_root P e
  have h1 := (mem_filter.mp (h hx)).2
  omega

theorem T_factor {i : ι} (h : B ⊆ P.single i) :
    sepPoly B * sepPoly (P.single i \ B) = P.T i := by
  rw [mul_comm];exact prod_sdiff h

def Free (P : Pencil ι K) (B : Finset K) : Prop := ∀ i,B ⊆ P.single i

theorem Free.inj (h : Free P B) {x : K} (hx : x ∈ B) :
    Function.Injective (fun i => (P.L.line i).eval x) := by
  intro i j e
  by_contra ne
  have := P.two ne e
  have := (mem_filter.mp (h i hx)).2
  omega

theorem strip (free : Free P B) {s : Finset ι} {g u : Bi K} (hg : td g < s.card)
    (fit : P.data.fit s g u) : C (sepPoly B)^2 ∣ g := by
  apply vertical_square P.L B (fun _ => free.inj) hg
  intro i hi
  have h := fit i hi
  change (P.T i)^2 * u.eval (P.L.line i) - (P.D i)^2 * g.eval (P.L.line i) = 0 at h
  apply (coprime_sep (free i)).pow.dvd_of_dvd_mul_left (y:=(P.D i)^2)
  rw [← sub_eq_zero.mp h,← T_factor (free i),mul_pow,mul_assoc]
  exact dvd_mul_right ..

end Larger

end OddSecants
