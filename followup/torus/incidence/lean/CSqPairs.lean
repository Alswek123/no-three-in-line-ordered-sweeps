import CSqBase
/-! Ordered pairs with no third collinear site. No condition on the other pairs. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

abbrev Pair := Pt × Pt
abbrev Pairs := Finset Pair
variable {T G E : Pairs}

def bad (m n : ℕ) (S : Board) : Pairs :=
  (S ×ˢ S).filter fun e => e.1 ≠ e.2 ∧
    ∃ R ∈ S, e.1 ≠ R ∧ e.2 ≠ R ∧ Collinear m n e.1 e.2 R

def diagonal (S : Board) : Pairs := S.image fun P => (P,P)

def damage (m n : ℕ) (S : Board) : Pairs := (diagonal S) ∪ bad m n S

def good (m n : ℕ) (S : Board) : Pairs := (S ×ˢ S) \ damage m n S

lemma diagonal_mem {t : Pair} : t ∈ diagonal S ↔ t.1 ∈ S ∧ t.1 = t.2 := by
  cases t
  simp [diagonal,← exists_and_right]
  constructor <;> rintro ⟨h,rfl⟩ <;> exact ⟨h,rfl⟩

lemma damage_sub : damage m n S ⊆ S ×ˢ S := by
  apply union_subset _ (filter_subset _ _)
  intro t ht
  obtain ⟨p,h,rfl⟩ := mem_image.mp ht
  exact mem_product.mpr ⟨h,h⟩

lemma damage_card : (damage m n S).card = S.card+(bad m n S).card := by
  have hd : Disjoint (diagonal S) (bad m n S) :=
    disjoint_left.mpr fun _ h k => (mem_filter.mp k).2.1 (diagonal_mem.mp h).2
  rw [damage,card_union_of_disjoint hd,diagonal,
    card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]

lemma joined_pairs : good m n S ∪ damage m n S = S ×ˢ S :=
  sdiff_union_of_subset damage_sub

lemma separate : Disjoint (good m n S) (damage m n S) := sdiff_disjoint

lemma good_parts {t : Pair} (h : t ∈ good m n S) :
    t.1 ∈ S ∧ t.2 ∈ S ∧ t.1 ≠ t.2 := by
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp a
  exact ⟨ha,hb,fun e => b (mem_union_left _ (diagonal_mem.mpr ⟨ha,e⟩))⟩

lemma closed {t : Pair} (h : t ∈ good m n S) (hR : R ∈ S)
    (hne : t.1 ≠ R) (hc : Line m n t.1 t.2 R) : t.2 = R := by
  by_contra ne
  obtain ⟨ha,_,hn⟩ := good_parts h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  exact b (mem_union_right _ (mem_filter.mpr ⟨a,hn,R,hR,hne,ne,line_iff.mp hc⟩))

lemma bad_empty (hc : NoThree m n S) : bad m n S = ∅ := by
  apply Subset.antisymm _ (empty_subset _)
  intro t ht
  obtain ⟨a,hn,R,hR,h1,h2,h3⟩ := mem_filter.mp ht
  obtain ⟨b,c⟩ := mem_product.mp a
  exact False.elim (hc t.1 b t.2 c R hR hn h1 h2 h3)

def Frame.score (F : Frame m n) (T : Pairs) : ℝ :=
  ∑ e ∈ T, F.w e.1 e.2

lemma Frame.score_zero (F : Frame m n) (T : Pairs) : 0 ≤ F.score T :=
  sum_nonneg fun _ _ => Nat.cast_nonneg _

lemma Frame.score_bound (F : Frame m n) (S : Board) :
    F.score (good m n S) ≤ S.card * (F.dirs.card:ℝ) := by
  let A (e : Pair) := ({e.1} : Board) ×ˢ F.hits e.1 e.2
  let T := good m n S
  have dis : (T : Set Pair).PairwiseDisjoint A := by
    intro t ht r hr ne
    apply disjoint_left.mpr
    rintro ⟨P,u⟩ h1 h2
    obtain ⟨ha,hb⟩ := mem_product.mp h1
    obtain ⟨hx,hy⟩ := mem_product.mp h2
    have he : t.1 = r.1 := (mem_singleton.mp ha).symm.trans (mem_singleton.mp hx)
    change u ∈ F.hits r.1 r.2 at hy
    rw [← he] at hy
    apply ne
    exact Prod.ext he (closed ht (good_parts hr).2.1 (he ▸ (good_parts hr).2.2)
      (F.joined _ _ _ _ hb hy))
  have sub : T.biUnion A ⊆ S ×ˢ F.dirs := by
    intro t ht
    obtain ⟨e,he,ht⟩ := mem_biUnion.mp ht
    obtain ⟨x,y⟩ := mem_product.mp ht
    exact mem_product.mpr ⟨(mem_singleton.mp x).symm ▸ (good_parts he).1,F.sub _ _ y⟩
  have hc := card_le_card sub
  rw [card_biUnion dis,card_product] at hc
  simp only [A,card_product,card_singleton,one_mul] at hc
  unfold score w
  exact_mod_cast hc

end
end TorusCount
