import TinyEnds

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

theorem separate_triples (h : Opt S) (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (w : heavy S = {a,c,d}) (ha : multiplicity S a = 3) (hc : multiplicity S c = 3)
    (q : (Fintype.card F = 7 ∧ multiplicity S d = 3) ∨
         (Fintype.card F = 9 ∧ multiplicity S d = 4))
    (dis : Disjoint (pts S a) (pts S c)) : Split S := by
  have z := cover3 h w
  have t : (pts S a ∩ pts S c).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp dis,card_empty]
  have w' : heavy S = {c,a,d} := by rw [w,insert_comm]
  by_cases u : 1 ≤ (cleaners S).card
  · obtain ⟨p,hp⟩ := has_end w ha dis ad
    obtain ⟨r,hr⟩ := has_end w' hc dis.symm cd
    have na : ¬ Disjoint (pts S a) (pts S d) :=
      fun k => incompatible h u ac.symm hr ⟨ha,fun _ => solos_of_disjoint w ha dis k⟩
    have nc : ¬ Disjoint (pts S c) (pts S d) :=
      fun k => incompatible h u ac hp ⟨hc,fun _ => solos_of_disjoint w' hc dis.symm k⟩
    obtain ⟨x,hx,dx⟩ := not_disjoint_iff.mp na
    obtain ⟨y,hy,dy⟩ := not_disjoint_iff.mp nc
    have g : 1 < ((pts S a ∪ pts S c) ∩ pts S d).card :=
      one_lt_card.mpr ⟨x,mem_inter.mpr ⟨mem_union_left _ hx,dx⟩,
        y,mem_inter.mpr ⟨mem_union_right _ hy,dy⟩,fun e => disjoint_left.mp dis (e ▸ hx) hy⟩
    have pc : PairClean S := ⟨h.2.1,by omega⟩
    obtain ⟨u,v,gu,gv,uv,up,vp⟩ := hp.2
    obtain ⟨i,_,gi,_⟩ := hr.2
    have j := ends_meet (odd_char h.1) pc ac gu gv hp.1 uv up vp gi
    exact (disjoint_left.mp dis hp.1 (pts_mem.mpr ⟨(pts_mem.mp hp.1).1,j⟩)).elim
  have g : ((pts S a ∪ pts S c) ∩ pts S d).card = 0 := by omega
  have b := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp g)
  exact ⟨by omega,a,c,d,ac,ad,cd,w,ha,hc,by omega,dis,
    b.mono_left subset_union_left,b.mono_left subset_union_right⟩

theorem nine_join (h : Opt S) (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (w : heavy S = {a,c,d}) (ha : multiplicity S a = 3) (hc : multiplicity S c = 3)
    (q : Fintype.card F = 9) (hd : multiplicity S d = 4)
    (pa : p ∈ pts S a) (pc : p ∈ pts S c) : False := by
  have z := cover3 h w
  have pos := card_pos.mpr (show (pts S a ∩ pts S c).Nonempty from ⟨p,mem_inter.mpr ⟨pa,pc⟩⟩)
  have := h.clean
  have zero : ((pts S a ∪ pts S c) ∩ pts S d).card = 0 := by omega
  have dis := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp zero)
  have m : PairClean S := ⟨h.2.1,by omega⟩
  have e : heavy S = {a,d,c} := by rw [w];ext;simp only [mem_insert,mem_singleton];tauto
  have g : heavy S = {c,d,a} := by rw [w];ext;simp only [mem_insert,mem_singleton];tauto
  obtain ⟨x,y,hx,hy,xy,xp,yp⟩ := (make_end e ha (dis.mono_left subset_union_left) ac pa pc).2
  obtain ⟨i,j,hi,hj,ij,ip,jp⟩ := (make_end g hc (dis.mono_left subset_union_right) ac.symm pc pa).2
  exact no_nine (odd_char h.1) m q ac ad cd hx hy pa hi hj pc xy xp yp ij ip jp hd
    fun i => disjoint_left.mp dis (mem_union_left _ pa) (pts_mem.mpr ⟨(pts_mem.mp pa).1,i⟩)

end Small

end OddSecants
