import IntegerGap

/-! Symmetry on even boards and larger witnesses, independently of the search. -/
namespace Prellberg
open Conic

def mirror (n : ℕ) (p : Point) : Point := (n-1-p.1,p.2)

theorem reflect_lower (n : ℕ) (e : ℤ) (h : n%2=0) :
    Dmono n e ≤ Dmono n (1-e) := by
  have inj : Function.Injective (mirror n) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp [mirror] at h
    simp [h.1,h.2]
  obtain ⟨S,m,g,w⟩ := attained n e
  rw [w,← Finset.card_image_of_injective _ inj]
  apply counted
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have l := m hq
    simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico,mirror] at l ⊢
    omega
  intro u hu v hv w hw uv uw vw
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hw
  rw [show det (mirror n a) (mirror n b) (mirror n c) = -det a b c by simp [det,mirror]; ring]
  exact neg_ne_zero.mpr (g _ ha _ hb _ hc (fun t => uv (congrArg _ t))
    (fun t => uw (congrArg _ t)) (fun t => vw (congrArg _ t)))

theorem even_colours (n : ℕ) (h : n%2=0) : Dmono n 0 = Dmono n 1 := by
  have a := reflect_lower n 0 h
  have b := reflect_lower n 1 h
  norm_num at a b
  exact le_antisymm a b

namespace More
theorem witness (l : List Point) (n k : ℕ) (e : ℤ)
    (geom : Board22.triples l = true) (unique : l.Nodup) (len : l.length = k)
    (ok : ∀ p ∈ l, 0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n ∧ (p.1+p.2)%2=e) :
    k ≤ Dmono n e := by
  have size : l.toFinset.card = k := (List.toFinset_card_of_nodup unique).trans len
  rw [← size]
  refine counted ?_ (Board22.triples_sound l geom)
  intro p hp
  simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico]
  have := ok p (List.mem_toFinset.mp hp)
  omega

set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def config24even : List Point :=
  [(0,10), (0,18), (1,5), (1,7), (2,12), (2,16), (4,2),
   (4,20), (5,7), (5,9), (6,18), (6,22), (7,19), (7,21),
   (8,0), (9,1), (9,3), (13,3), (13,21), (15,11), (15,23),
   (16,0), (16,4), (17,17), (17,23), (18,2), (18,4), (19,19),
   (20,16), (20,22), (21,1), (21,9), (22,8), (22,20), (23,13),
   (23,17)]

theorem lower24even (e : ℤ) (he : e=0 ∨ e=1) : 36 ≤ Dmono 24 e := by
  have t := witness config24even 24 36 0 (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  rcases he with rfl|rfl
  · exact t
  rwa [← even_colours _ (by decide)]

def config25odd : List Point :=
  [(0,5), (0,13), (1,14), (1,18), (2,5), (2,11), (3,2),
   (3,6), (4,19), (4,23), (5,16), (5,24), (6,1), (6,15),
   (7,4), (7,22), (8,1), (8,15), (11,0), (11,22), (13,2),
   (13,4), (16,3), (16,21), (17,0), (17,24), (18,9), (18,17),
   (19,6), (20,21), (21,14), (21,16), (22,3), (22,23), (23,8),
   (23,20), (24,7), (24,9)]

theorem lower25odd : 38 ≤ Dmono 25 1 :=
  witness config25odd 25 38 1 (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)

def config28even : List Point :=
  [(0,6), (0,10), (1,5), (1,19), (2,12), (2,24), (3,7),
   (3,23), (4,4), (4,16), (5,3), (5,7), (6,22), (6,26),
   (8,8), (8,14), (9,23), (9,27), (10,18), (10,26), (11,1),
   (11,3), (12,4), (15,27), (17,1), (17,25), (18,0), (18,6),
   (20,2), (20,14), (22,2), (22,8), (23,17), (23,25), (24,10),
   (24,20), (25,5), (25,13), (26,22), (26,24), (27,11), (27,17)]

theorem lower28even (e : ℤ) (he : e=0 ∨ e=1) : 42 ≤ Dmono 28 e := by
  have t := witness config28even 28 42 0 (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
  rcases he with rfl|rfl
  · exact t
  rwa [← even_colours _ (by decide)]

#print axioms Prellberg.More.lower24even
#print axioms Prellberg.More.lower25odd
#print axioms Prellberg.More.lower28even
end More
end Prellberg
