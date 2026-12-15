import TinyFew

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}
variable {a c d e r : PG F}

theorem short_cost {j : ℕ} (h : 3 ≤ j) (u : penalty j ≤ 8) :
    j ≤ 4 ∧ penalty j+8 = 4*j := by
  have := small_cost h (by omega)
  omega

theorem three_heavy (h : Opt S) (hq : Fintype.card F ≤ 9)
    (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (w : heavy S = {a,c,d}) : Hub S ∨ Split S := by
  have e := h.sum
  rw [w,sum_insert (by simp [ac,ad]),sum_insert (by simp [cd]),sum_singleton] at e
  have ha : 3 ≤ multiplicity S a := heavy_mem.mp (by rw [w];simp)
  have hc : 3 ≤ multiplicity S c := heavy_mem.mp (by rw [w];simp)
  have hd : 3 ≤ multiplicity S d := heavy_mem.mp (by rw [w];simp)
  have pa := (costs ha).1
  have pc := (costs hc).1
  have pd := (costs hd).1
  have g := short_cost ha (by omega)
  have u := short_cost hc (by omega)
  have v := short_cost hd (by omega)
  by_cases i : multiplicity S a = 4
  · have t : heavy S = {c,d,a} := by rw [w];ext;simp only [mem_insert,mem_singleton];tauto
    exact (nine_triples h cd ac.symm ad.symm t (by omega) (by omega) (by omega) i).elim
  by_cases j : multiplicity S c = 4
  · have t : heavy S = {a,d,c} := by rw [w];ext;simp only [mem_insert,mem_singleton];tauto
    exact (nine_triples h ad ac cd.symm t (by omega) (by omega) (by omega) j).elim
  by_cases k : multiplicity S d = 4
  · exact (nine_triples h ac ad cd w (by omega) (by omega) (by omega) k).elim
  exact seven_triples h ac ad cd w (by omega) (by omega) (by omega) (by omega)

theorem all_triples_hub (h : Opt S) (hq : 9 ≤ Fintype.card F)
    (all : ∀ l ∈ heavy S,multiplicity S l = 3) : Hub S := by
  obtain ⟨n,hn⟩ := empty_line (by omega) h.2.1 h.2.2
  choose v hv using fun i : S => finite_chart (hn i.val i.property)
  have inj : Function.Injective v := by
    intro i j e
    apply Subtype.ext
    apply (forward n).act_inj
    rw [hv,hv,e]
  have hm : Fintype.card S = Fintype.card F + 2 := by rw [Fintype.card_coe,h.2.1]
  let s := genericShift F
  let P := s.pencil v inj hm
  have ht : (2:RatFunc F) ≠ 0 := by
    simpa only [map_ofNat,map_zero] using s.f.injective.ne (odd_char h.1)
  have exactP : P.odds.card = 2*Fintype.card F-2 := by
    refine le_antisymm ?_ (P.lower_bound ht (odd_order h.1) h.1 hm)
    rw [← h.2.2]
    refine (s.lift_le v inj hm).trans (card_le_card_of_injOn ((pull n).act ∘ affine) ?_
      ((pull n).act_inj.comp affine_inj).injOn)
    intro l hl
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Function.comp_apply,in_chart S n v hv]
    exact (mem_filter.mp hl).2
  have e (r) : multiplicity S ((pull n).act (affine r)) = P.wt (s.code r) := by
    rw [in_chart S n v hv,← s.through_code v inj hm]
    rfl
  have tr : P.Triples := by
    intro z hz
    obtain ⟨ha,w⟩ := P.mem_rich.mp hz
    obtain ⟨d,_,hd⟩ := mem_image.mp ha
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < P.wt z by omega)
    have b : s.code (d,intercept d (v i)) = z := by
      apply Prod.ext hd
      change s.beta d (intercept d (v i)) = z.2
      rw [← s.on_graph,hd]
      exact P.through_iff.mp hi
    rw [← b,← e] at w ⊢
    exact all _ (heavy_mem.mpr w)
  obtain ⟨i,hub⟩ := P.triple_hub ht hq hm exactP tr
  refine ⟨i.val,i.property,fun l hl => ⟨all _ (heavy_mem.mpr hl),?_⟩⟩
  obtain ⟨r,rfl⟩ := chart_rich n v hv hl
  rw [e] at hl
  have rich : s.code r ∈ P.rich := P.mem_rich.mpr ⟨mem_image_of_mem _ (mem_univ r.1),hl⟩
  have hi := hub _ rich
  change i ∈ (s.pencil v inj hm).through (s.code r) at hi
  rw [s.through_code] at hi
  rw [inc_change,hv,affine_inc]
  exact (mem_filter.mp hi).2

end Small

end OddSecants
