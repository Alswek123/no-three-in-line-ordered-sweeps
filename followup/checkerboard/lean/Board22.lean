import Integral

/-! The published 33-point witness of Grisha Pochuev, independently checked
in Lean, and the complementary bound 34. Source data at
https://github.com/Grisha-Pochuev/monochromatic-no-three-in-line-solver/blob/c37a7242c150ab2e41da7b10c9a49370e7abe1af/22x22/config_33.json
This module does not use any result of the exhaustive search. -/

namespace Prellberg.Board22

open Conic

def corners : List Point :=
  [
   (0,4), (1,7), (1,15), (2,4), (2,16), (3,9),
   (3,19), (4,8), (4,20), (5,1), (5,17), (7,3),
   (7,7), (8,0), (9,21), (10,0), (10,18), (11,3),
   (11,21), (12,20), (14,16), (15,1), (15,5), (16,2),
   (16,10), (18,2), (18,6), (19,17), (19,19), (20,8),
   (20,18), (21,5), (21,15)]

def pairs (a : Point) : List Point → Bool
  | [] => true
  | b :: l => (l.all fun c => decide (det a b c ≠ 0)) && pairs a l

def triples : List Point → Bool
  | [] => true
  | a :: l => pairs a l && triples l

lemma neg (a b c : Point) : det a c b = -det a b c := by unfold det; ring
lemma rotate (a b c : Point) : det c a b = det a b c := by unfold det; ring

lemma pairs_sound (a : Point) (l : List Point) (h : pairs a l = true) :
    ∀ b ∈ l, ∀ c ∈ l, b ≠ c → det a b c ≠ 0 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [pairs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    intro u hu v hv uv
    rcases List.mem_cons.mp hu with ue|um
    · subst u
      exact h.1 v ((List.mem_cons.mp hv).resolve_left uv.symm)
    rcases List.mem_cons.mp hv with ve|vm
    · subst v
      rw [neg]
      exact neg_ne_zero.mpr (h.1 u um)
    exact ih h.2 _ um _ vm uv

lemma triples_sound (l : List Point) (h : triples l = true) :
    noThree l.toFinset := by
  induction l with
  | nil => simp [noThree]
  | cons a l ih =>
    simp only [triples, Bool.and_eq_true] at h
    have hp := pairs_sound a l h.1
    intro b hb c hc d hd bc bd cd
    simp only [List.mem_toFinset, List.mem_cons] at hb hc hd
    rcases hb with rfl|hb
    · exact hp c (hc.resolve_left bc.symm) d (hd.resolve_left bd.symm) cd
    rcases hc with rfl|hc
    · rw [rotate]
      exact hp d (hd.resolve_left cd.symm) b hb bd.symm
    rcases hd with rfl|hd
    · rw [← rotate]
      exact hp b hb c hc bc
    exact ih h.2 _ (List.mem_toFinset.mpr hb) _ (List.mem_toFinset.mpr hc)
      _ (List.mem_toFinset.mpr hd) bc bd cd

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem witness : noThree corners.toFinset := by
  exact triples_sound corners (by decide +kernel)

def flip (p : Point) : Point := (21-p.1,p.2)

lemma flipped {S : Finset Point} (leg : noThree S) : noThree (S.image flip) := by
  intro u hu v hv w hw uv uw vw
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hw
  rw [show det (flip a) (flip b) (flip c) = -det a b c by simp [det,flip]; ring]
  exact neg_ne_zero.mpr (leg _ ha _ hb _ hc
    (fun h => uv (congrArg flip h)) (fun h => uw (congrArg flip h)) (fun h => vw (congrArg flip h)))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem lower (e : ℤ) (he : e=0 ∨ e=1) : 33 ≤ Dmono 22 e := by
  have sites : ∀ p ∈ corners, 0 ≤ p.1 ∧ p.1 < 22 ∧ 0 ≤ p.2 ∧ p.2 < 22 ∧ (p.1+p.2)%2=0 := by
    decide +kernel
  have size : corners.toFinset.card = 33 := by
    rw [List.toFinset_card_of_nodup (by decide +kernel)]
    rfl
  rcases he with rfl|rfl
  · rw [← size]
    refine counted ?_ witness
    intro p hp
    simp only [cells, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    have := sites p (List.mem_toFinset.mp hp)
    omega
  · have inj : Function.Injective flip := by
      rintro ⟨a,b⟩ ⟨c,d⟩ h
      simp [flip] at h
      simp [h.1,h.2]
    rw [← size,← Finset.card_image_of_injective _ inj]
    refine counted ?_ (flipped witness)
    intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    simp only [cells, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, flip]
    have := sites q (List.mem_toFinset.mp hq)
    omega

open Board Board.Grid

theorem bounds (e : ℤ) (he : e=0 ∨ e=1) :
    33 ≤ Dmono 22 e ∧ Dmono 22 e ≤ 34 := by
  obtain ⟨r⟩ := rootExists
  have h := integer_bound 22 e he
  rw [lp_eq 22 he] at h
  have l : (Dmono 22 e : ℝ) < 35 := by
    have u := h.trans (upper_rate r 22 (by decide) e)
    norm_num at u
    linarith [(alpha_range r).2]
  exact ⟨lower e he, Nat.le_of_lt_succ (by exact_mod_cast l)⟩

#print axioms Prellberg.Board22.bounds
end Prellberg.Board22
