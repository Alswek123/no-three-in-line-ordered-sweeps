import TinyZoom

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

theorem Sides.opt (h : Sides S a c d) : Opt S := by
  have val (l : PG F) (hl : l ∈ heavy S) : multiplicity S l = 3 := by
    rw [h.lines] at hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl
    · exact h.ca
    · exact h.cc
    exact h.cd'
  have u : ((heavy S).card) = 3 := by rw [h.lines];simp [h.ac,h.ad,h.cd]
  have e : triples S = 3 := by
    have r (l : PG F) : (multiplicity S l).choose 3 =
        if l ∈ heavy S then 1 else 0 := by
      split
      · rename_i hl
        rw [val _ hl,Nat.choose_self]
      rename_i n
      exact Nat.choose_eq_zero_of_lt (lt_of_not_ge (mt heavy_mem.mpr n))
    simp only [triples,r,← card_filter,filter_mem_eq_inter,univ_inter,u]
  have b := (triple_global S).2.mpr (by
    intro l
    by_cases n : 3 ≤ multiplicity S l
    · exact (val _ (heavy_mem.mpr n)).le
    omega)
  rw [e,h.q,h.size] at b
  rw [Opt,h.q,h.size]
  exact ⟨by decide,rfl,by omega⟩

theorem Sides.no_hub (h : Sides S a c d) : ¬ Hub S := by
  rintro ⟨p,hp,v⟩
  exact disjoint_left.mp h.ab0 (pts_mem.mpr ⟨hp,(v a h.ca.ge).2⟩)
    (pts_mem.mpr ⟨hp,(v c h.cc.ge).2⟩)

theorem three_sections {A B D : Finset (PG F)}
    (aa : ∀ p ∈ A, Inc a p) (bb : ∀ p ∈ B, Inc c p) (dd : ∀ p ∈ D, Inc d p)
    (cross : ∀ p ∈ A, ∀ x ∈ B, ∀ y ∈ D, ∀ l, Inc l p → Inc l x → Inc l y → False)
    (l : PG F) (hl : 3 ≤ multiplicity (A ∪ B ∪ D) l) :
    l ∈ ({a,c,d}:Finset (PG F)) := by
  by_contra off
  simp only [mem_insert,mem_singleton,not_or] at off
  have lim (W : Finset (PG F)) (m : PG F) (e : ∀ p ∈ W, Inc m p)
      (ne : l ≠ m) : (pts W l).card ≤ 1 :=
    card_le_one.mpr fun _ hi _ hj => unique ne (pts_mem.mp hi).2
      (e _ (pts_mem.mp hi).1) (pts_mem.mp hj).2 (e _ (pts_mem.mp hj).1)
  have ha := lim A a aa off.1
  have hb := lim B c bb off.2.1
  have hd := lim D d dd off.2.2
  have z : 3 ≤ ((pts A l ∪ pts B l) ∪ pts D l).card := by
    rw [multiplicity,filter_union,filter_union] at hl;exact hl
  have x := card_union_le (pts A l) (pts B l)
  have y := card_union_le (pts A l ∪ pts B l) (pts D l)
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (pts A l).card by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (pts B l).card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (pts D l).card by omega)
  simp only [pts_mem] at hp hi hj
  exact cross p hp.1 i hi.1 j hj.1 l hp.2 hi.2 hj.2

variable {A B D : Finset F}

theorem Avoid.no_cross (h : Avoid A B D) (p : PG F) (hp : p ∈ A.image (atX 0))
    (x : PG F) (hx : x ∈ B.image (atY 0)) (y : PG F) (hy : y ∈ D.image far)
    (l : PG F) (lp : Inc l p) (lx : Inc l x) (ly : Inc l y) : False := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  rcases line_cases l with rfl|⟨⟨_|t,r⟩,rfl⟩
  · exact infinity_inl _ lp
  · simp [far] at ly
  simp [far] at ly
  subst t
  simp [atX,atY,intercept] at lp lx
  exact h.miss a ha b hb c hc (by linear_combination lp-lx)

omit [Fintype F] in
theorem Avoid.sections (h : Avoid A B D) :
    pts (triangleSet A B D) (upright 0) = A.image (atX 0) ∧
    pts (triangleSet A B D) (line 0 0) = B.image (atY 0) ∧
    pts (triangleSet A B D) (infinity F) = D.image far := by
  have xa : (A.image (atX 0)).filter (Inc (upright 0)) = A.image (atX 0) :=
    filter_true_of_mem (by simp [atX,upright,intercept])
  have xb : (B.image (atY 0)).filter (Inc (upright 0)) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨e,i⟩ := mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp e
    have z : x ≠ 0 := fun h0 => h.nb (h0 ▸ hx)
    simp [atY,upright,intercept,z] at i
  have xc : (D.image far).filter (Inc (upright 0)) = ∅ := by simp [filter_eq_empty_iff,far,upright]
  have ya : (A.image (atX 0)).filter (Inc (line 0 0)) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨e,i⟩ := mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp e
    have z : x ≠ 0 := fun h0 => h.na (h0 ▸ hx)
    simp [atX,line,intercept,z] at i
  have yb : (B.image (atY 0)).filter (Inc (line 0 0)) = B.image (atY 0) :=
    filter_true_of_mem (by simp [atY,line,intercept])
  have yc : (D.image far).filter (Inc (line 0 0)) = ∅ := by
    apply eq_empty_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨e,i⟩ := mem_filter.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp e
    have z : x ≠ 0 := fun h0 => h.nd (h0 ▸ hx)
    simp [far,line,z,Ne.symm z] at i
  have za : (A.image (atX 0)).filter (Inc (infinity F)) = ∅ := by simp [filter_eq_empty_iff,atX]
  have zb : (B.image (atY 0)).filter (Inc (infinity F)) = ∅ := by simp [filter_eq_empty_iff,atY]
  have zc : (D.image far).filter (Inc (infinity F)) = D.image far :=
    filter_true_of_mem (by simp [far])
  simp [pts,triangleSet,filter_union,xa,xb,xc,ya,yb,yc,za,zb,zc]

theorem Avoid.sides {A B D : Finset F} (h : Avoid A B D) (hq : Fintype.card F=7) :
    Sides (triangleSet A B D) (upright 0) (line 0 0) (infinity F) := by
  have a : (A.image (atX 0)).card = 3 :=
    (card_image_of_injective _ (fun _ _ e => congrArg Prod.snd (Sum.inl.inj e))).trans h.a
  have b : (B.image (atY 0)).card = 3 :=
    (card_image_of_injective _ (fun _ _ e => congrArg Prod.fst (Sum.inl.inj e))).trans h.b
  have d : (D.image far).card = 3 :=
    (card_image_of_injective _ (fun _ _ e => Option.some.inj (Sum.inr.inj e))).trans h.d
  have ab : Disjoint (A.image (atX 0)) (B.image (atY 0)) := by
    rw [disjoint_left]
    intro p hp hq'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨y,_,e⟩ := mem_image.mp hq'
    have z : x = 0 := (congrArg Prod.snd (Sum.inl.inj e)).symm
    exact h.na (z ▸ hx)
  have ad : Disjoint (A.image (atX 0)) (D.image far) := by simp [disjoint_left,atX,far]
  have bd : Disjoint (B.image (atY 0)) (D.image far) := by simp [disjoint_left,atY,far]
  obtain ⟨x,y,z⟩ := h.sections
  have cx : multiplicity (triangleSet A B D) (upright 0) = 3 := (congrArg Finset.card x).trans a
  have cy : multiplicity (triangleSet A B D) (line 0 0) = 3 := (congrArg Finset.card y).trans b
  have cz : multiplicity (triangleSet A B D) (infinity F) = 3 := (congrArg Finset.card z).trans d
  refine ⟨hq,?_,?_,?_,?_,?_,cx,cy,cz,?_,?_,?_⟩
  · rw [triangleSet,card_union_of_disjoint (disjoint_union_left.mpr ⟨ad,bd⟩),
      card_union_of_disjoint ab,a,b,d]
  · exact fun e => by have t := affine_inj e;cases t
  · intro e
    have t : Inc (upright (0:F)) (atX 0 0) := by simp [upright,atX,intercept]
    rw [e] at t;exact infinity_inl _ t
  · intro e
    have t : Inc (line (0:F) 0) (atX 0 0) := by simp [line,atX,intercept]
    rw [e] at t;exact infinity_inl _ t
  · apply Subset.antisymm
    · exact fun _ hl => three_sections (by simp [atX,upright,intercept])
        (by simp [atY,line,intercept]) (by simp [far]) h.no_cross _ (heavy_mem.mp hl)
    simp [insert_subset_iff,cx,cy,cz]
  · rw [x,y];exact ab
  · rw [x,z];exact ad
  rw [y,z];exact bd

theorem exceptional_best (hq : Fintype.card F=7) :
    Opt (exceptional F) ∧ ¬Hub (exceptional F) := by
  have h := (rooted hq).sides hq
  exact ⟨h.opt,h.no_hub⟩

end Small

end OddSecants
