import EqFull
noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

theorem ordinary_count {q : ℕ} (hq : 3 ≤ q) (hm : Fintype.card ι = q+2)
    (eq : P.odds.card = 2*q-2) (tr : P.Triples)
    (i : ι) (hub : ∀ z ∈ P.rich, i ∈ P.through z) :
    (P.A.filter (fun a => P.wt (P.mark i a) = 2)).card = 2 := by
  have sz := P.count
  let R := P.A.filter fun a => 3 ≤ P.wt (P.mark i a)
  have ri : R.image (P.mark i) = P.rich := by
    ext z
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact P.mem_rich.mpr (mem_filter.mp ha)
    intro hz
    have e : P.mark i z.1 = z := Prod.ext rfl (P.through_iff.mp (hub z hz))
    exact mem_image.mpr ⟨z.1,mem_filter.mpr ⟨(P.mem_rich.mp hz).1,by rw [e,tr z hz]⟩,e⟩
  have rc := congrArg Finset.card ri
  rw [card_image_of_injective _ (P.mark_inj i)] at rc
  have loc (a) (ha : a ∈ P.A) : P.wt (P.mark i a) =
      1 + (if P.wt (P.mark i a) = 2 then 1 else 0) +
          (if 3 ≤ P.wt (P.mark i a) then 2 else 0) := by
    have hp := P.site_pos (P.mark_mem (i:=i) ha)
    by_cases h : 3 ≤ P.wt (P.mark i a)
    · rw [tr _ (P.mem_rich.mpr ⟨ha,h⟩)]
      decide
    split_ifs <;> omega
  have t := sum_congr (s₁:=P.A) rfl loc
  rw [P.per_line,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const] at t
  simp only [smul_eq_mul,mul_one] at t
  unfold R at rc
  have := (P.count3 tr).2
  omega
end Pencil

variable {F : Type*} [Field F] [Fintype F]
def tangents (T : Finset (PG F)) (p : PG F) :=
  univ.filter fun l => Inc l p ∧ multiplicity T l = 1

theorem tangent_chart (S : Finset (PG F)) (n : PG F)
    (v : S → F × F) (hv : ∀ i : S, (forward n).act i.val = .inl (v i))
    (inj : Function.Injective v) (hm : Fintype.card S = Fintype.card F + 2)
    (i : S) (s : Shift F K) :
    (tangents (S.erase i.val) i.val).card =
      ((s.pencil v inj hm).A.filter fun a =>
        (s.pencil v inj hm).wt ((s.pencil v inj hm).mark i a) = 2).card := by
  let P := s.pencil v inj hm
  let r := fun d => (d,intercept d (v i))
  let f := fun d => (pull n).act (affine (r d))
  have fi : Function.Injective f := fun _ _ e =>
    congrArg Prod.fst (affine_inj ((pull n).act_inj e))
  have inc (d) : Inc (f d) i.val := by unfold f; rw [inc_change,hv,affine_inc]
  have mult (d) : multiplicity S (f d) = P.wt (P.mark i (s.alpha d)) := by
    unfold f
    rw [in_chart S n v hv,← s.through_code v inj hm]
    have b : s.code (r d) = P.mark i (s.alpha d) :=
      Prod.ext rfl (s.on_graph (v i) d).symm
    rw [b];rfl
  let D := univ.filter fun d => P.wt (P.mark i (s.alpha d)) = 2
  have one (d) : multiplicity (S.erase i.val) (f d) = 1 ↔ d ∈ D := by
    rw [multiplicity,filter_erase,card_erase_of_mem (mem_filter.mpr ⟨i.property,inc d⟩)]
    change multiplicity S (f d) - 1 = 1 ↔ _
    rw [mult]
    simp only [D,mem_filter,mem_univ,true_and]
    omega
  have im : tangents (S.erase i.val) i.val = D.image f := by
    ext l
    constructor
    · intro hl
      obtain ⟨_,a,b⟩ := mem_filter.mp hl
      obtain ⟨m,rfl⟩ := Finite.surjective_of_injective (pull n).act_inj l
      rw [inc_change,hv] at a
      have ma := mem_univ m
      rw [← all_lines] at ma
      rcases mem_insert.mp ma with rfl|mm
      · exact False.elim (infinity_inl _ a)
      obtain ⟨⟨d,y⟩,_,rfl⟩ := mem_image.mp mm
      rw [affine_inc] at a
      change intercept d (v i) = y at a
      subst y
      exact mem_image.mpr ⟨d,(one d).mp b,rfl⟩
    intro hl
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hl
    exact mem_filter.mpr ⟨mem_univ _,inc d,(one d).mpr hd⟩
  rw [im,card_image_of_injective _ fi]
  have e : P.A.filter (fun a => P.wt (P.mark i a) = 2) = D.image s.alpha := by
    change (univ.image s.alpha).filter _ = _
    rw [filter_image]
  rw [show _ = D.image s.alpha from e,card_image_of_injective _ s.alpha_inj]
end OddSecants
