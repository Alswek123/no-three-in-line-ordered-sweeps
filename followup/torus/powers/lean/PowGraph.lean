import PowViews
/-!
In a full configuration an entire class is a graph. For any two
of its sites, congruence of y modulo a power of p forces congruence
of x modulo the next power.
-/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}

def cluster (S : Board) (p d : ℕ) (P : Pt) : Board :=
  S.filter (fun Q => z p (d+1) ∣ Q.1-P.1)

def Band (p d : ℕ) (S T : Board) : Prop :=
  T ⊆ S ∧ ∀ P ∈ T, ∀ Q ∈ S, z p d ∣ Q.1-P.1 ∧ (Q ∈ T ↔ z p (d+1) ∣ Q.1-P.1)

lemma band_view (hp : p.Prime) (f : Band p d S T) (hP : P ∈ T) :
    ∀ Q ∈ S \ T, View p a b d P Q := by
  intro Q hQ
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hQ
  have e := f.2 P hP Q h1
  exact view_of_unit hp e.1 (mt e.2.mpr h2)

lemma band_build (S : Board) (P : Pt)
    (hf : ∀ Q ∈ S, z p d ∣ Q.1-P.1) : Band p d S (cluster S p d P) := by
  refine ⟨filter_subset _ _,?_⟩
  intro U hU Q hQ
  have he := mem_filter.mp hU
  refine ⟨?_,?_⟩
  · simpa only [sub_sub_sub_cancel_right] using dvd_sub (hf Q hQ) (hf U he.1)
  · rw [cluster,mem_filter,and_iff_right hQ]
    constructor
    · intro e
      simpa only [sub_sub_sub_cancel_right] using dvd_sub e he.2
    · intro e
      simpa only [sub_add_sub_cancel] using dvd_add e he.2

lemma exact_cluster (hp : p.Prime) (ha : 0 < a) (h : Cap (z p b) (z p a) S)
    (hc : S.card = 2*p^a) : ∃ d T, Band p d S T ∧ T.card = p^a := by
  obtain ⟨P,hP⟩ := Finset.card_pos.mp (show 0 < S.card by rw [hc]; exact Nat.mul_pos (by decide) (Nat.pow_pos hp.pos))
  obtain ⟨d,hd,R,hR,hn⟩ := common_prefix hp ha h hc P
  let T := cluster S p d P
  have hb : Band p d S T := band_build S P hd
  have he : P ∈ T := mem_filter.mpr ⟨hP,by simp⟩
  have hr : R ∉ T := fun et => hn (mem_filter.mp et).2
  have upper := view_bound h hP sdiff_subset
    (show P ∉ S \ T from fun hx => (mem_sdiff.mp hx).2 he) (band_view hp hb he)
  have lower : T.card ≤ p^a := by
    apply view_bound (d:=d) h hR hb.1 hr
    intro Q hQ
    have e := hb.2 Q hQ R hR
    apply view_of_unit hp
    · simpa using dvd_neg.mpr e.1
    · intro h'
      exact hr (e.2.mpr (by simpa using dvd_neg.mpr h'))
  have := card_sdiff_add_card_eq_card hb.1
  exact ⟨d,T,hb,by omega⟩

lemma no_view (hp : p.Prime) (h : Cap (z p b) (z p a) S)
    (hc : S.card = 2*p^a) (f : Band p d S T) (ht : T.card = p^a)
    (hP : P ∈ T) (hQ : Q ∈ T) (hne : P ≠ Q) : ¬ View p a b d P Q := by
  intro he
  have q : Q ∉ S \ T := fun e => (mem_sdiff.mp e).2 hQ
  have ub : (insert Q (S \ T)).card ≤ p^a := by
    apply view_bound (d:=d) h (f.1 hP) (insert_subset (f.1 hQ) sdiff_subset)
    · intro e
      rcases mem_insert.mp e with eq|hi
      · exact hne eq
      · exact (mem_sdiff.mp hi).2 hP
    · intro R hr
      rcases mem_insert.mp hr with e|hr'
      · exact e.symm ▸ he
      · exact band_view hp f hP R hr'
  rw [card_insert_of_not_mem q] at ub
  have := card_sdiff_add_card_eq_card f.1
  omega

def Contracts (p : ℕ) (T : Board) : Prop :=
  ∀ P ∈ T, ∀ Q ∈ T, ∀ j, z p j ∣ Q.2-P.2 → z p (j+1) ∣ Q.1-P.1

theorem full_graph (hp : p.Prime) (ha : 0 < a) (h : Cap (z p b) (z p a) S)
    (hc : S.card = 2*p^a) (hv : Valid (z p b) (z p a) S) :
    ∃ T ⊆ S, Contracts p T ∧ Set.InjOn Prod.snd (T : Set Pt) ∧ T.image Prod.snd = box p a := by
  obtain ⟨d,T,f,ht⟩ := exact_cluster hp ha h hc
  have hi : Set.InjOn Prod.snd (T : Set Pt) := by
    intro P hP Q hQ he
    by_contra ne
    exact no_view hp h hc f ht hP hQ ne
      (view_same_row hp (f.2 P hP Q (f.1 hQ)).1 he.symm)
  refine ⟨T,f.1,?_,hi,?_⟩
  · intro P hP Q hQ j hy
    by_cases ne : P = Q
    · subst Q; simp
    by_contra hn
    have he : ¬ z p (d+j+1) ∣ Q.1-P.1 :=
      fun e => hn (dvd_trans (z_dvd p (by omega)) e)
    exact no_view hp h hc f ht hP hQ ne
      (view_transfer hp (f.2 P hP Q (f.1 hQ)).1 hy he)
  · apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hy
      exact mem_Ico.mpr (hv P (f.1 hP)).2.2
    · rw [count_box,card_image_of_injOn hi,ht]

end TorusPower
