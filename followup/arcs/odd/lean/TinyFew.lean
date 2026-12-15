import TinyJoins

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

theorem small_cost {j : ℕ} (h : 3 ≤ j) (e : penalty j ≤ 16) :
    (j=3 ∧ penalty j=4) ∨ (j=4 ∧ penalty j=8) ∨ (j=5 ∧ penalty j=16) := by
  rcases (costs h).2.2 with rfl|rfl|rfl|f
  · decide
  · decide
  · decide
  omega

theorem one_heavy (h : Opt S) (hq : Fintype.card F ≤ 9) (w : heavy S = {a}) : Hub S := by
  have e := h.sum
  rw [w,sum_singleton] at e
  have ha : 3 ≤ multiplicity S a := heavy_mem.mp (by rw [w];simp)
  have b := cover_size S
  rw [h.2.1,w,singleton_biUnion,pts_card] at b
  have u := h.clean
  have pr := small_cost ha (by omega)
  have size : multiplicity S a=3 := by omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (pts S a).card by rw [pts_card,size];decide)
  refine ⟨p,(pts_mem.mp hp).1,fun l hl => ?_⟩
  have g := heavy_mem.mpr hl
  rw [w,mem_singleton] at g
  rw [g]
  exact ⟨size,(pts_mem.mp hp).2⟩

theorem two_heavy_aux (h : Opt S) (hq : Fintype.card F ≤ 9)
    (ac : a ≠ c) (w : heavy S = {a,c}) (ha : multiplicity S a = 3) : Hub S := by
  have e := h.sum
  rw [w,sum_insert (by simp [ac]),sum_singleton,ha,show penalty 3 = 4 by decide] at e
  have hc : 3 ≤ multiplicity S c := heavy_mem.mp (by rw [w];simp)
  have k := small_cost hc (by omega)
  have b := cover_size S
  rw [h.2.1,w,biUnion_insert,singleton_biUnion] at b
  have u := h.clean
  have s := card_union_add_card_inter (pts S a) (pts S c)
  rw [pts_card,pts_card] at s
  by_cases dis : Disjoint (pts S a) (pts S c)
  · have z : heavy S = {a,c,c} := by simp [w]
    have f : Plain S a := ⟨ha,fun _ => solos_of_disjoint z ha dis dis⟩
    by_cases q : Fintype.card F=7
    · exact (full_impossible ⟨h.2.1,by omega⟩ q f).elim
    have eq : multiplicity S c = 3 := by omega
    have t : heavy S = {c,a,a} := by simp [w,pair_comm]
    obtain ⟨p,hp⟩ := has_end t eq dis.symm ac.symm
    exact (incompatible h (by omega) ac.symm hp f).elim
  obtain ⟨p,hp,hy⟩ := not_disjoint_iff.mp dis
  have pos := card_pos.mpr (show (pts S a ∩ pts S c).Nonempty from ⟨p,mem_inter.mpr ⟨hp,hy⟩⟩)
  refine ⟨p,(pts_mem.mp hp).1,fun l hl => ?_⟩
  have g := heavy_mem.mpr hl
  rw [w,mem_insert,mem_singleton] at g
  rcases g with rfl|rfl
  · exact ⟨ha,(pts_mem.mp hp).2⟩
  exact ⟨by omega,(pts_mem.mp hy).2⟩

theorem two_heavy (h : Opt S) (hq : Fintype.card F ≤ 9)
    (ac : a ≠ c) (w : heavy S = {a,c}) : Hub S := by
  have e := h.sum
  rw [w,sum_insert (by simp [ac]),sum_singleton] at e
  have b := cover_size S
  rw [h.2.1,w,biUnion_insert,singleton_biUnion] at b
  have z := card_union_le (pts S a) (pts S c)
  rw [pts_card,pts_card] at z
  have x := h.clean
  have ha : 3 ≤ multiplicity S a := heavy_mem.mp (by rw [w];simp)
  have hc : 3 ≤ multiplicity S c := heavy_mem.mp (by rw [w];simp)
  have g := small_cost ha (by omega)
  have u := small_cost hc (by omega)
  by_cases k : multiplicity S a = 3
  · exact two_heavy_aux h hq ac w k
  exact two_heavy_aux h hq ac.symm (by rw [w,pair_comm]) (by omega)

end Small

end OddSecants
