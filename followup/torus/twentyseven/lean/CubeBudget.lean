import CubeBeam

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

theorem sub_here (hp : p ∈ S) : p ∈ subcell S p := sure (sure hp)
theorem cl_here (hp : p ∈ S) (d : J) : p ∈ cluster S d p := sure (sure hp)
theorem sub_cl (S : Board) (p : Pt) (d : J) : subcell S p ⊆ cluster S d p := by
  intro q hq
  obtain ⟨h,e⟩ := in_box.mp hq
  exact in_cluster.mpr ⟨h,congrArg (z d) e⟩
theorem deep_here (hp : p ∈ S) (d : J) : p ∈ deep S d p := sure (sub_here hp)

theorem budget (h : Cap 27 27 S) (p : Pt) (d : J) :
    (rest S d (base p)).card + 3*(cluster S d p).card + 9*(deep S d p).card ≤
      18 + 3*(subcell S p).card := by
  have s := sum_le_sum (s:=univ) (fun t _ => one_t h d p t)
  rw [sum_add_distrib,all_t,← mul_sum,sum_const,card_univ,fCard,smul_eq_mul] at s
  have e := match_sum S d p
  omega

theorem all_budget (h : Cap 27 27 S) (hp : p ∈ S) :
    S.card + 2*(cell S (base p)).card + 6*(subcell S p).card ≤ 45 := by
  have l := sum_le_sum (s:=univ) (fun d _ => budget h p d)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_cluster,sum_deep,sum_const,
    card_univ,jCard,smul_eq_mul] at l
  have a := total S (base p)
  have c : 0 < (box (subcell S p) high (high p)).card := card_pos.mpr ⟨p,sure (sub_here hp)⟩
  omega

theorem budget_out (h : Cap 27 27 S) (hp : p ∈ S) (d : J) :
    (rest S d (base p)).card + 3*(cluster S d p).card ≤ 9 + 3*(subcell S p).card := by
  have g := budget h p d
  have l := card_pos.mpr ⟨p,deep_here hp d⟩
  omega

theorem budget_cap (h : Cap 27 27 S) (_hp : p ∈ S) (d : J) :
    (rest S d (base p)).card + 9*(deep S d p).card ≤ 18 := by
  have g := budget h p d
  have k := card_le_card (sub_cl S p d)
  omega

theorem out_nine (h : Cap 27 27 S) (hp : p ∈ S) (d : J) : (rest S d (base p)).card ≤ 9 := by
  have g := budget_out h hp d
  have k := card_le_card (sub_cl S p d)
  omega

theorem sum_four (f : J → ℕ) {i j k : J} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∃ l : J, i ≠ l ∧ j ≠ l ∧ k ≠ l ∧ ∑ d, f d = f i+f j+f k+f l := by
  have e : ({i,j,k}:Finset J).card = 3 := card_eq_three.mpr ⟨_,_,_,ij,ik,jk,rfl⟩
  obtain ⟨l,hl,ho⟩ := exists_mem_not_mem_of_card_lt_card
    (show ({i,j,k}:Finset J).card < (univ:Finset J).card by rw [e,card_univ,jCard];decide)
  simp only [mem_insert,mem_singleton,not_or] at ho
  obtain ⟨li,lj,lk⟩ := ho
  have he : ({l,i,j,k}:Finset J) = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_insert_of_not_mem (by simp [li,lj,lk]),e,
      card_univ,jCard])
  refine ⟨l,Ne.symm li,Ne.symm lj,Ne.symm lk,?_⟩
  rw [← he,sum_insert (by simp [li,lj,lk]),sum_insert (by simp [ij,ik]),sum_insert (by simp [jk]),
    sum_singleton]
  omega

theorem deep_two (h : Cap 27 27 S) (hp : p ∈ S) (d : J) : (deep S d p).card ≤ 2 := by
  have e := budget_cap h hp d
  omega

theorem sub_two (h : Cap 27 27 S) (n : 21 ≤ S.card) (hp : p ∈ S) :
    (subcell S p).card ≤ 2 := by
  by_contra! hc
  have m := all_budget h hp
  have sb := card_le_card (box_sub (cell S (base p)) mid (mid p))
  change (subcell S p).card ≤ (cell S (base p)).card at sb
  have cc : (cell S (base p)).card = 3 := by omega
  have sc : subcell S p = cell S (base p) :=
    eq_of_subset_of_card_le (box_sub _ _ _) (by omega)
  have g := card_eq_three.mp cc
  obtain ⟨x,y,w,xy,xw,yw,g⟩ := g
  have hx : x ∈ subcell S p := by rw [sc,g];simp
  have hy : y ∈ subcell S p := by rw [sc,g];simp
  have hw : w ∈ subcell S p := by rw [sc,g];simp
  have pair {x y : Pt} (hx : x ∈ subcell S p) (hy : y ∈ subcell S p) (e : x ≠ y) :
      ∃ i, (rest S i (base p)).card = 0 ∧ x ∈ deep S i x ∧ y ∈ deep S i x ∧
        z i (high x) = z i (high y) := by
    obtain ⟨i,hi⟩ := direction (high x) (high y)
    obtain ⟨hx',xm⟩ := in_box.mp hx
    obtain ⟨hx'',xb⟩ := in_box.mp hx'
    have xx := deep_here hx'' i
    have yy : y ∈ deep S i x := by
      refine in_box.mpr ⟨?_,hi.symm⟩
      unfold subcell
      rw [xb,xm]
      exact hy
    have t := dbl xx yy e
    have b := budget_cap h hx'' i
    rw [xb] at b
    exact ⟨i,by omega,xx,yy,hi⟩
  obtain ⟨i,hi,_,_,ei⟩ := pair hx hy xy
  obtain ⟨j,hj,_,_,ej⟩ := pair hx hw xw
  obtain ⟨k,hk,_,_,ek⟩ := pair hy hw yw
  have no (d : J) (e : z d (high x) = z d (high y)) (f : z d (high x) = z d (high w)) : False := by
    obtain ⟨hx',xm⟩ := in_box.mp hx
    obtain ⟨hx'',xb⟩ := in_box.mp hx'
    have a : subcell S x = subcell S p := by unfold subcell;rw [xb,xm]
    have yy : y ∈ deep S d x := in_box.mpr ⟨a.symm ▸ hy,e.symm⟩
    have ww : w ∈ deep S d x := in_box.mpr ⟨a.symm ▸ hw,f.symm⟩
    exact (show ¬ 3 ≤ (deep S d x).card by have := deep_two h hx'' d;omega)
      (triple (deep_here hx'' d) yy ww xy xw yw)
  have ij : i ≠ j := by rintro rfl;exact no _ ei ej
  have ik : i ≠ k := by rintro rfl;exact no _ ei (ei.trans ek)
  have jk : j ≠ k := by rintro rfl;exact no _ (ej.trans ek.symm) ej
  obtain ⟨l,_,_,_,sl⟩ := sum_four (fun d => (rest S d (base p)).card) ij ik jk
  have v := total S (base p)
  have t := out_nine h hp l
  omega

end Cube27
