import PowRoom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!
Sum the disjoint sets of line labels. The nonzero y values of
each fixed p-adic order use the same amount of the direction budget.
-/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


variable {F : ℤ → Pt}

structure Graph (p a k : ℕ) (F : ℤ → Pt) : Prop where
  point : ∀ y ∈ box p a, (F y).2 = y
  gap : ∀ y ∈ box p a, ∀ j, z p j ∣ y → z p (j+1) ∣ (F y).1 - (F 0).1
  cap : Cap (z p (a+k)) (z p a) ((box p a).image F)

lemma zero_box (hp : p.Prime) : (0:ℤ) ∈ box p a := mem_Ico.mpr ⟨le_rfl,pos hp _⟩

lemma make_graph (hp : p.Prime) (ha : 0 < a)
    (h : Cap (z p (a+k)) (z p a) S)
    (hc : S.card = 2*p^a) (hv : Valid (z p (a+k)) (z p a) S) :
    ∃ F, Graph p a k F := by
  classical
  obtain ⟨T,hs,ht,_,he⟩ := full_graph hp ha h hc hv
  have hm (y : ℤ) (hy : y ∈ box p a) : ∃ Q ∈ T, Q.2 = y :=
    mem_image.mp (show y ∈ T.image Prod.snd by rwa [he])
  let F : ℤ → Pt := fun y => if e : y ∈ box p a then Classical.choose (hm y e) else (0,y)
  have hf (y : ℤ) (hy : y ∈ box p a) : F y ∈ T ∧ (F y).2 = y := by
    simp only [F,dif_pos hy]
    exact Classical.choose_spec (hm y hy)
  refine ⟨F,fun y hy => (hf y hy).2,?_,h.sub ?_⟩
  · intro y hy j hj'
    have h0 : (0:ℤ) ∈ box p a := zero_box hp
    apply ht _ (hf _ h0).1 _ (hf _ hy).1 j
    rwa [(hf _ h0).2,(hf _ hy).2,sub_zero]
  · intro Q hq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    exact hs (hf y hy).1

lemma Graph.separate (h : Graph p a k F) (hp : p.Prime)
    {x y : ℤ} (hx : x ∈ box p a) (hy : y ∈ box p a) (nx : x ≠ 0)
    (ny : y ≠ 0) {l : Label} (u : l ∈ room p a k (F 0) (F x))
    (v : l ∈ room p a k (F 0) (F y)) : x = y := by
  have h0 : (0:ℤ) ∈ box p a := zero_box hp
  have ne : ∀ a₀ ∈ box p a, ∀ b₀ ∈ box p a, a₀ ≠ b₀ → F a₀ ≠ F b₀ := by
    intro u hu v hv he he'
    apply he
    rw [← h.point u hu,← h.point v hv,he']
  by_contra he
  exact h.cap _ (mem_image_of_mem _ h0) _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)
    (ne _ h0 _ hx nx.symm) (ne _ h0 _ hy ny.symm) (ne _ hx _ hy he)
    ⟨_,_,(room_mem.mp u).2,(room_mem.mp v).2⟩

lemma inside (hp : p.Prime) (hj : j < a) {u : ℤ} (hu : u ∈ units p (a-j)) :
    z p j*u ∈ box p a ∧ z p j*u ≠ 0 ∧ ¬ z p (j+1) ∣ z p j*u := by
  obtain ⟨e,n⟩ := mem_units.mp hu
  obtain ⟨e1,e2⟩ := mem_Ico.mp e
  have hm : z p j*u ∈ box p a :=
    mem_Ico.mpr ⟨mul_nonneg (pos hp _).le e1,
      (mul_lt_mul_of_pos_left e2 (pos hp _)).trans_eq (zsub p hj.le)⟩
  have hd : ¬ z p (j+1) ∣ z p j*u := mt (scale_order hp) n
  exact ⟨hm,fun eq => hd (by rw [eq];exact dvd_zero _),hd⟩

noncomputable def layer (p a k : ℕ) (F : ℤ → Pt) (j : ℕ) : Finset Label :=
  (units p (a-j)).biUnion fun u => room p a k (F 0) (F (z p j*u))

lemma Graph.layer_bound (h : Graph p a k F) (hp : p.Prime) (hj : j < a) :
    (p-1)*p^(a-1) ≤ (layer p a k F j).card := by
  let R (u : ℤ) := room p a k (F 0) (F (z p j*u))
  have hd : (units p (a-j) : Set ℤ).PairwiseDisjoint R := by
    intro u hu v hv ne
    apply Finset.disjoint_left.mpr
    intro l hl he
    obtain ⟨m,n,_⟩ := inside hp hj hu
    obtain ⟨s,t,_⟩ := inside hp hj hv
    exact ne (mul_left_cancel₀ (pos hp j).ne' (h.separate hp m s n t hl he))
  have he : ∀ u ∈ units p (a-j), p^j ≤ (R u).card := by
    intro u hu
    obtain ⟨m,_,nn⟩ := inside hp hj hu
    have e : (F (z p j*u)).2 - (F 0).2 = z p j*u := by
      rw [h.point _ m,h.point _ (zero_box hp),sub_zero]
    exact room_lower hp hj (by rw [e];exact dvd_mul_right _ _) (by rwa [e])
      (h.gap _ m j (dvd_mul_right _ _))
  change _ ≤ ((units p (a-j)).biUnion R).card
  rw [card_biUnion hd]
  refine le_trans ?_ (Finset.sum_le_sum he)
  rw [sum_const,smul_eq_mul,count_units hp (by omega),mul_assoc,← pow_add,
    show a-j-1+j=a-1 by omega]

end TorusPower
