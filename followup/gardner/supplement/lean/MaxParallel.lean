import MaxSlope
import MaxRay
import Mathlib.Tactic.LinearCombination

namespace MCap
open Finset
noncomputable section

variable {p q m n S t : ℕ}

def xset (p q m : ℕ) : Finset ℕ := (range p).filter fun x => 3*m ≤ q*x%p ∧ q*x%p < 4*m

lemma xset_card (h : Good p q m) : (xset p q m).card = m := by
  have perm : (range p).image (fun x => q*x%p) = range p := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact mem_range.mpr (Nat.mod_lt _ h.prime.pos)
    · rw [card_image_of_injOn]
      exact fun x hx y hy => h.perm (mem_range.mp hx) (mem_range.mp hy)
  have e : (xset p q m).card = (Ico (3*m) (4*m)).card := by
    refine card_bij (fun x _ => q*x%p) ?_ ?_ ?_
    · exact fun x hx => mem_Ico.mpr (mem_filter.mp hx).2
    · exact fun x hx y hy => h.perm (mem_range.mp (mem_filter.mp hx).1)
        (mem_range.mp (mem_filter.mp hy).1)
    · intro y hy
      have b := mem_Ico.mp hy
      have t := h.thin
      have ym : y ∈ range p := mem_range.mpr (by omega)
      rw [←perm] at ym
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ym
      exact ⟨x,mem_filter.mpr ⟨hx,b⟩,rfl⟩
  rw [e,Nat.card_Ico]
  omega

def parallel (p q m : ℕ) := range m ×ˢ xset p q m

def first (S t : ℕ) (v : ℕ × ℕ) : Label := ⟨t,S/2-(v.1+1),v.2⟩
def second (S t : ℕ) (v : ℕ × ℕ) : Label := ⟨t,S-(first S t v).r,v.2⟩

def wide (p m S : ℕ) : Prop := 24*m ≤ S ∧ S + 24*m ≤ p

def slope (p m t S : ℕ) : ℤ := S + if t < m then 2*(p:ℤ) else -2*(p:ℤ)

lemma ends {v : ℕ × ℕ} (ht : t < 2*m) (hs : wide p m S) (hv : v ∈ parallel p q m) :
    Valid p q m (first S t v) ∧ Valid p q m (second S t v) ∧
    (first S t v).r < S/2 ∧ S/2 < (second S t v).r ∧
    (first S t v).r+(second S t v).r = S := by
  simp only [parallel,mem_product,xset,mem_filter,mem_range] at hv
  unfold wide at hs
  simp only [first,second,Valid]
  omega

lemma secant_dir {v : ℕ × ℕ} (ht : t < 2*m) (hs : wide p m S)
    (hv : v ∈ parallel p q m) :
    ∃ d : ℤ, offset p q m (second S t v) - offset p q m (first S t v) =
      zoom d (q,slope p m t S) := by
  have sum := (ends ht hs hv).2.2.2.2
  have e : ((first S t v).r:ℤ) + (second S t v).r = S := by exact_mod_cast sum
  refine ⟨(p:ℤ)*((second S t v).r - ((first S t v).r:ℤ)),?_⟩
  have ex : (second S t v).x = (first S t v).x := rfl
  have et : (second S t v).t = t := rfl
  have ft : (first S t v).t = t := rfl
  apply Prod.ext <;>
    simp only [offset,centre,zoom,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,
      para,liftR,slope,et,ft,ex] <;> split <;> ring_nf <;>
    linear_combination (p:ℤ)*((second S t v).r - ((first S t v).r:ℤ)) * e

lemma offset_inj (h : Good p q m) {i j : Label} (hi : Valid p q m i) (hj : Valid p q m j)
    (he : offset p q m i = offset p q m j) : i = j :=
  site_inj h (fun _ => 0) hi hj (by simp only [site,he])

lemma offset_cap (h : Good p q m) : Cap ((labels p q m).image (offset p q m)) := by
  have eq : site p q m (fun _ => 0) = offset p q m := by
    funext i
    simp [site,zoom]
  rw [←eq]
  exact raw_cap h _

lemma common_line {a b c v w : Pt}
    (hd : ∃ d, b-a = zoom d v) (ha : cross v (w-a) = 0) (hc : cross v (w-c) = 0) :
    det a b c = 0 := by
  obtain ⟨d,h⟩ := hd
  rw [det,h]
  have e : cross v (c-a) = 0 := by
    rw [show cross v (c-a) = cross v (w-a) - cross v (w-c) by
      simp only [cross,Prod.fst_sub,Prod.snd_sub]; ring,ha,hc,sub_zero]
  rw [show cross (zoom d v) (c-a) = d * cross v (c-a) by
    simp only [cross,zoom]; ring,e,mul_zero]


def shifts (p q m n S t : ℕ) (z : Pt) (v : ℕ × ℕ) : Finset Pt :=
  (box p n).filter fun A =>
    cross (q,slope p m t S) (z-(offset p q m (first S t v)+zoom p A)) = 0

lemma parallel_disjoint (h : Good p q m) (ht : t < 2*m) (hs : wide p m S)
    (z : Pt) (n : ℕ) : Set.PairwiseDisjoint (parallel p q m : Set (ℕ × ℕ))
      (shifts p q m n S t z) := by
  intro v hv w hw ne
  apply disjoint_left.mpr
  intro A av aw
  have e := (mem_filter.mp av).2
  have g := (mem_filter.mp aw).2
  rw [add_comm,←sub_sub] at e g
  have col := common_line (secant_dir ht hs hv) e g
  obtain ⟨i,j,iv,jv,_⟩ := ends ht hs (show v ∈ parallel p q m from hv)
  obtain ⟨k,_,iw,_,_⟩ := ends ht hs (show w ∈ parallel p q m from hw)
  have mem {l : Label} (l' : Valid p q m l) :
      offset p q m l ∈ (labels p q m).image (offset p q m) :=
    mem_image_of_mem _ ((mem_labels _).mpr l')
  refine offset_cap h _ (mem i) _ (mem j) _ (mem k) ?_ ?_ ?_ col
  · exact fun eq => (ne_of_lt (iv.trans jv)) (congrArg Label.r (offset_inj h i j eq))
  · intro eq
    have f := offset_inj h i k eq
    have r := congrArg Label.r f
    have x := congrArg Label.x f
    simp only [first] at iv iw r x
    have ev : v.1 < m := mem_range.mp (mem_product.mp hv).1
    have ew : w.1 < m := mem_range.mp (mem_product.mp hw).1
    unfold wide at hs
    exact ne (Prod.ext (by omega) x)
  · exact fun eq => (ne_of_gt (iw.trans jv)) (congrArg Label.r (offset_inj h j k eq))

def GoodShift (p q m t : ℕ) (z A : Pt) : Prop :=
  ∃ i j : Label, Valid p q m i ∧ Valid p q m j ∧ i ≠ j ∧ i.t = t ∧ j.t = t ∧
    det (offset p q m i+zoom p A) (offset p q m j+zoom p A) z = 0

def wins (p q m n : ℕ) (z : Pt) (t : ℕ) : Finset Pt := by
  classical
  exact (box p n).filter (GoodShift p q m t z)

lemma win_covered (h : Good p q m) {A : ℕ → Pt} {z : Pt}
    (hw : A t ∈ wins p q m n z t) :
    Covered ((labels p q m).image (site p q m A)) z := by
  classical
  obtain ⟨i,j,hi,hj,ne,it,jt,e⟩ := (mem_filter.mp hw).2
  exact ⟨_,mem_image_of_mem _ ((mem_labels _).mpr hi),_,mem_image_of_mem _ ((mem_labels _).mpr hj),
    fun f => ne (site_inj h A hi hj f),by simpa only [site,it,jt] using e⟩

lemma shift_subset (ht : t < 2*m) (hs : wide p m S)
    {z : Pt} {v : ℕ × ℕ} (hv : v ∈ parallel p q m) :
    shifts p q m n S t z v ⊆ wins p q m n z t := by
  classical
  intro A ha
  obtain ⟨b,e⟩ := mem_filter.mp ha
  obtain ⟨i,j,iv,jv,_⟩ := ends ht hs hv
  refine mem_filter.mpr ⟨b,_,_,i,j,fun eq => (ne_of_lt (iv.trans jv)) (congrArg Label.r eq),
    rfl,rfl,?_⟩
  obtain ⟨d,hd⟩ := secant_dir ht hs hv
  rw [det,add_sub_add_right_eq_sub,hd]
  rw [show ∀ u v, cross (zoom d u) v = d * cross u v by
    intro u v; simp only [cross,zoom]; ring,e,mul_zero]

end
end MCap
