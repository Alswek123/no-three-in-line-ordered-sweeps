import DoubleMap
import Problem
open Finset
namespace Rectangle

def lies (s : Finset Pt) (n : ℕ) (e : ℤ) : Prop := s ⊆ Prellberg.cells n e

lemma cap_image {ι : Type} (f : ι → Pt) (S : Finset ι) {L : Pt → ℤ}
    (h : degreeTwo (fun i => L (f i))) : bounded (S.image f) L := by
  intro z
  by_contra! big
  obtain ⟨x,hx,y,hy,w,hw,xy,xw,yw⟩ := two_lt_card.mp big
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  obtain ⟨hw,ew⟩ := mem_filter.mp hw
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  obtain ⟨c,_,rfl⟩ := mem_image.mp hw
  exact yw (congrArg f (h a b c (ex.trans ey.symm) (ex.trans ew.symm)
    (fun e => xy (congrArg f e)) (fun e => xw (congrArg f e))))

lemma placed {s : Finset Pt} {q : ℕ} {e : ℤ} (b : box q e s)
    (C : Inp s → Bool) (i : Idx s) : duo q C i ∈ Prellberg.cells (2*q+1) 1 := by
  have hi := b _ i.1.property
  cases ei : i.2 <;> cases u : C i.1 <;>
    simp only [duo,loc,ei,u,Bool.false_eq_true,↓reduceIte,Prellberg.cells,
      mem_filter,mem_product,mem_Ico] <;> omega

theorem doubled {q : ℕ} {e : ℤ} {S : Finset Pt}
    (b : box q e S) (ok : lines S) :
    ∃ T : Finset Pt, T ⊆ Prellberg.cells (2*q+1) 1 ∧
      lines T ∧ T.card=2*S.card := by
  obtain ⟨C,h⟩ := split_pairs (degree_of_cap ok.1) (degree_of_cap ok.2.1)
  have r := degrees b (C:=C) h ok
  refine ⟨univ.image (duo q C),?_,⟨cap_image _ _ r.1,cap_image _ _ r.2.1,
    cap_image _ _ r.2.2.1,cap_image _ _ r.2.2.2⟩,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact placed b C i
  · rw [card_image_of_injective _ (one_to_one b (C:=C) h)]
    simp [Idx,Inp,mul_comm]

theorem indicator {n : ℕ} {e : ℤ} {S : Finset Pt}
    (sub : S ⊆ Prellberg.cells n e) (k : lines S) :
    Prellberg.feasible n e (fun p => if p ∈ S then 1 else 0) := by
  let w := fun p => if p ∈ S then (1:ℝ) else 0
  have rest (g : Pt → ℝ) : (∑ p ∈ Prellberg.cells n e, g p * w p) = ∑ p ∈ S, g p := by
    rw [← Finset.sum_subset sub (by intro x _ hx; simp [w,hx])]
    exact Finset.sum_congr rfl fun x hx => by simp [w,hx]
  have lim (u : Pt → ℤ) (h : bounded S u) (l : ℤ) :
      (∑ p ∈ Prellberg.cells n e, if u p = l then w p else 0) ≤ 2 := by
    have r := rest (fun x => if u x = l then 1 else 0)
    simp only [ite_mul,one_mul,zero_mul] at r
    rw [r,Finset.sum_boole]
    exact_mod_cast h l
  exact ⟨fun p _ => by dsimp; split <;> norm_num,
    lim Prod.fst k.1,lim Prod.snd k.2.1,lim plus k.2.2.1,lim minus k.2.2.2⟩

#print axioms doubled
end Rectangle
