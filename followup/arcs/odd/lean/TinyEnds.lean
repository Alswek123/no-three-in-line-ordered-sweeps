import TinyCover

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

def End (S : Finset (PG F)) (l p : PG F) :=
  p ∈ pts S l ∧ ∃ x y, Solo S l x ∧ Solo S l y ∧ x ≠ y ∧ x ≠ p ∧ y ≠ p

def Plain (S : Finset (PG F)) (l : PG F) :=
  multiplicity S l = 3 ∧ ∀ p ∈ pts S l, Solo S l p

theorem make_end (w : heavy S = {a,c,d}) (ha : multiplicity S a = 3)
    (ac : Disjoint (pts S a) (pts S c)) (ad : a ≠ d)
    (hp : p ∈ pts S a) (hp' : p ∈ pts S d) : End S a p := by
  have card : ((pts S a).erase p).card = 2 := by rw [card_erase_of_mem hp,pts_card,ha]
  have h (x) (hx : x ∈ (pts S a).erase p) : Solo S a x := by
    obtain ⟨n,hx⟩ := mem_erase.mp hx
    refine ⟨hx,ha,?_⟩
    intro l hl i
    have g := heavy_mem.mpr hl
    rw [w] at g
    simp only [mem_insert,mem_singleton] at g
    rcases g with rfl|rfl|rfl
    · rfl
    · exact (disjoint_left.mp ac hx (pts_mem.mpr ⟨(pts_mem.mp hx).1,i⟩)).elim
    exact (n (unique ad (pts_mem.mp hx).2 i (pts_mem.mp hp).2 (pts_mem.mp hp').2)).elim
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp (show 1 < _ by rw [card];decide)
  exact ⟨hp,x,y,h x hx,h y hy,xy,(mem_erase.mp hx).1,(mem_erase.mp hy).1⟩

theorem has_end (w : heavy S = {a,c,d}) (ha : multiplicity S a = 3)
    (ac : Disjoint (pts S a) (pts S c)) (ad : a ≠ d) :
    ∃ p, End S a p := by
  by_cases b : Disjoint (pts S a) (pts S d)
  · obtain ⟨x,y,p,xy,xp,yp,e⟩ := card_eq_three.mp ((pts_card S a).trans ha)
    have u {z} (hz : z ∈ pts S a) := solos_of_disjoint w ha ac b hz
    exact ⟨p,by simp [e],x,y,u (by simp [e]),u (by simp [e]),xy,xp,yp⟩
  obtain ⟨p,hp,hp'⟩ := not_disjoint_iff.mp b
  exact ⟨p,make_end w ha ac ad hp hp'⟩

theorem incompatible (h : Opt S) (pc : 1 ≤ (cleaners S).card)
    (ac : a ≠ c) (ha : End S a p) (hc : Plain S c) : False := by
  obtain ⟨z,hz⟩ := card_pos.mp pc
  obtain ⟨_,u,v,gu,gv,uv,_,_⟩ := ha
  obtain ⟨x,y,r,xy,xr,yr,e⟩ := card_eq_three.mp ((pts_card S c).trans hc.1)
  exact one_clean (odd_char h.1) h.2.1 (cleaners_mem.mp hz) ac uv xy xr yr gu gv
    (hc.2 _ (by simp [e])) (hc.2 _ (by simp [e])) (hc.2 _ (by simp [e]))

theorem full_impossible (h : PairClean S) (hq : Fintype.card F = 7) (ha : Plain S a) : False := by
  obtain ⟨x,y,r,xy,xr,yr,e⟩ := card_eq_three.mp ((pts_card S a).trans ha.1)
  exact no_three_solo h hq (ha.2 _ (by simp [e])) (ha.2 _ (by simp [e])) (ha.2 _ (by simp [e])) xy xr yr

end Small

end OddSecants
