import CubeStrip

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

abbrev beam (S : Board) (d : J) (a : V) (t y : F) :=
  box (strip S d a) (T d t) y
abbrev away (S : Board) (d : J) (p : Pt) (t : F) :=
  box (rest S d (base p)) (T d t) (T d t p)
abbrev matchW (S : Board) (d : J) (p : Pt) (t : F) :=
  box (cluster S d p) (W d t) (W d t p)
abbrev ray (S : Board) (d : J) (a : V) (t y k x : F) :=
  box (beam S d a t y) (L d t k) x

theorem thin (h : Cap 27 27 S) (d : J) (a : V) (t y k x : F) :
    (ray S d a t y k x).card ≤ 2 := by
  apply (h.sub (show ray S d a t y k x ⊆ S from fun p hp =>
    (in_box.mp (in_box.mp (in_box.mp hp).1).1).1)).bound
  intro p hp q hq r hr
  simp only [ray,beam,strip,in_box] at hp hq hr
  exact line_of (hp.1.1.2.trans hq.1.1.2.symm) (hp.1.1.2.trans hr.1.1.2.symm)
    (hp.1.2.trans hq.1.2.symm) (hp.1.2.trans hr.1.2.symm)
    (hp.2.trans hq.2.symm) (hp.2.trans hr.2.symm)

theorem parts (S : Board) (d : J) (p : Pt) (t : F) :
    (cluster S d p).card + (away S d p t).card =
      (beam S d (base p) t (T d t p)).card := by
  let b := beam S d (base p) t (T d t p)
  have g : cluster S d p = b.filter (fun q => base q = base p) := by
    ext q
    simp only [b,beam,cluster,site,strip,cell,in_box,mem_filter,T]
    constructor
    · rintro ⟨⟨h,e⟩,f⟩
      exact ⟨⟨⟨h,congrArg (z d) e⟩,by rw [e,f]⟩,e⟩
    · rintro ⟨⟨⟨h,_⟩,f⟩,e⟩
      rw [e] at f
      exact ⟨⟨h,e⟩,sub_left_inj.mp f⟩
  have l : away S d p t = b.filter (fun q => base q ≠ base p) := by
    ext q
    simp only [b,beam,away,strip,in_box,in_rest,mem_filter]
    exact ⟨fun h => ⟨⟨⟨h.1.1,h.1.2.1⟩,h.2⟩,h.1.2.2⟩,fun h => ⟨⟨h.1.1.1,h.1.1.2,h.2⟩,h.1.2⟩⟩
  rw [g,l]
  exact filter_card_add_filter_neg_card_eq_card (s:=b) (fun q => base q = base p)

theorem at_most (h : Cap 27 27 S) (d : J) (p : Pt) (t k : F) :
    (box (away S d p t) (L d t k) (L d t k p)).card + (matchW S d p t).card ≤ 2 := by
  let A := box (away S d p t) (L d t k) (L d t k p)
  let B' := matchW S d p t
  have dis : Disjoint A B' := by
    rw [disjoint_left]
    intro q ha hb
    exact (in_rest.mp (in_box.mp (in_box.mp ha).1).1).2.2 (in_box.mp (in_box.mp (in_box.mp hb).1).1).2
  have sub : A ∪ B' ⊆ ray S d (base p) t (T d t p) k (L d t k p) := by
    intro q hq
    rcases mem_union.mp hq with ha|hb
    · obtain ⟨ha,f⟩ := in_box.mp ha
      obtain ⟨ha,g⟩ := in_box.mp ha
      obtain ⟨ha,e,_⟩ := in_rest.mp ha
      exact in_box.mpr ⟨in_box.mpr ⟨in_box.mpr ⟨ha,e⟩,g⟩,f⟩
    · obtain ⟨hb,f⟩ := in_box.mp hb
      obtain ⟨hb,g⟩ := in_box.mp hb
      obtain ⟨hb,e⟩ := in_box.mp hb
      exact in_box.mpr ⟨in_box.mpr ⟨in_box.mpr ⟨hb,congrArg (z d) e⟩,by simp only [T,e,g]⟩,
        by simp only [L,f,e]⟩
  have lim := (card_le_card sub).trans (thin h _ _ _ _ _ _)
  rw [card_union_of_disjoint dis] at lim
  exact lim

theorem one_t (h : Cap 27 27 S) (d : J) (p : Pt) (t : F) :
    (away S d p t).card + 3 * (matchW S d p t).card ≤ 6 := by
  have l := sum_le_sum (s:=univ) (fun k _ => at_most h d p t k)
  have f : ∑ k, (box (away S d p t) (L d t k) (L d t k p)).card = (away S d p t).card :=
    add_sum (g:=W d t) (f:=fun q => u d (base q)) (x:=u d (base p)) (y:=W d t p)
      (fun q hq => rest_ne (in_box.mp hq).1)
  rw [sum_add_distrib,f,sum_const,sum_const,card_univ,fCard,smul_eq_mul,smul_eq_mul] at l
  exact l

theorem all_t (S : Board) (d : J) (p : Pt) :
    ∑ t, (away S d p t).card = (rest S d (base p)).card :=
  add_sum (g:=fun q => B (Z d q)) (f:=fun q => u d (base q)) (x:=u d (base p)) (y:=B (Z d p))
    (fun _ hq => rest_ne hq)

theorem match_sum (S : Board) (d : J) (p : Pt) :
    (∑ t, (matchW S d p t).card) + (subcell S p).card =
      (cluster S d p).card + 3 * (deep S d p).card := by
  let C := cluster S d p
  have h₁ : box C mid (mid p) = subcell S p := by
    ext q
    rw [in_box]
    change (q ∈ cluster S d p ∧ mid q = mid p) ↔ q ∈ subcell S p
    rw [in_cluster]
    unfold subcell
    simp only [in_box]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,congrArg (z d) h.2⟩,h.2⟩⟩
  have h₂ : C.filter (fun q => mid q = mid p ∧ z d (high q) = z d (high p)) = deep S d p := by
    unfold deep
    rw [← h₁]
    ext q
    simp only [in_box,mem_filter,and_assoc]
  have count (q : Pt) (hq : q ∈ C) :
      (∑ t, if W d t q = W d t p then 1 else 0 : ℕ) + (if mid q = mid p then 1 else 0) =
      1 + 3*(if mid q = mid p ∧ z d (high q) = z d (high p) then 1 else 0) := by
    have e := (in_box.mp (in_box.mp hq).1).2
    have f := (in_box.mp hq).2
    by_cases m : mid q = mid p
    · have w (t : F) : W d t q = W d t p ↔ z d (high q) = z d (high p) := by
        rw [← sub_eq_zero,diff_w d t e f,diff_high d e m,m,sub_self,mul_zero,sub_zero,sub_eq_zero]
      by_cases z' : z d (high q) = z d (high p) <;> simp [w,m,z',fCard]
    · have v : u d (mid q) ≠ u d (mid p) := fun hu => m (zu (in_cluster.mp hq).2 hu)
      have w (t : F) : W d t q = W d t p ↔
          t = (B (tail (Z d q))-B (tail (Z d p)))/(u d (mid q)-u d (mid p)) := by
        rw [← sub_eq_zero,diff_w d t e f,sub_eq_zero,eq_div_iff (sub_ne_zero.mpr v),eq_comm]
      simp [w,m]
  have g := sum_congr (rfl : C = C) count
  rw [sum_add_distrib,sum_add_distrib,sum_comm] at g
  simp only [← mul_sum,sum_boole,Nat.cast_id,sum_const,smul_eq_mul,mul_one] at g
  rw [← h₁,← h₂]
  exact g

end Cube27
