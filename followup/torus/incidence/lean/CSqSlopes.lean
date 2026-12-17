import CSqBase
/-! The two direction charts over a prime power. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

def ax (p a k : ℕ) : Frame (p^(a+k)) (p^a) where
  Idx := ℤ
  dirs := box p a
  hits P Q := (box p a).filter (fun t => On (z p (a+k)) (z p a) P 1 t Q)
  sub := fun _ _ => filter_subset _ _
  joined := by
    intro P Q R u hu hv
    rw [Nat.cast_pow,Nat.cast_pow]
    exact ⟨1,u,(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩

def bx (p a k : ℕ) : Frame (p^(a+k)) (p^a) where
  Idx := Label
  dirs := pool p a k
  hits := room p a k
  sub := fun _ _ _ h => (room_mem.mp h).1
  joined := by
    intro P Q R u hu hv
    rw [Nat.cast_pow,Nat.cast_pow]
    exact ⟨_,_,(room_mem.mp hu).2,(room_mem.mp hv).2⟩

lemma ax_size (p a k : ℕ) : (ax p a k).dirs.card = p^a := count_box _ _

lemma bx_size (hp : p.Prime) (ha : 0 < a) (k : ℕ) :
    (bx p a k).dirs.card ≤ (k*(p-1)+1)*p^(a-1) := pool_size hp ha k

lemma bx_zero (hp : p.Prime) (ha : 0 < a) :
    (bx p a 0).dirs.card = p^(a-1) := by
  simp [bx,pool,count_mult hp ha]

lemma ax_last (h : Agree (p^a) P Q) (k : ℕ) :
    (ax p a k).hits P Q = (ax p a k).dirs := by
  apply Finset.filter_true_of_mem
  intro t _
  refine ⟨Q.1-P.1,by simp [Int.ModEq],Int.modEq_iff_dvd.mpr ?_⟩
  simp only [Agree,Nat.cast_pow] at h
  exact dvd_sub h.2 (dvd_mul_of_dvd_right h.1 t)

lemma ax_first (hp : p.Prime) (k : ℕ) (hj : j < a)
    (h : Agree (p^j) P Q) (hn : ¬ z p (j+1) ∣ Q.1-P.1) :
    (p:ℝ)^j ≤ (ax p a k).w P Q := by
  simp only [Agree,Nat.cast_pow] at h
  obtain ⟨u,hu,un⟩ := exact_factor h.1 hn
  obtain ⟨v,hv⟩ := h.2
  obtain ⟨W,hw,he⟩ := many_roots (y:=v) hp hj un
  have sub : W ⊆ (ax p a k).hits P Q := by
    intro t ht
    obtain ⟨hm,eq,_⟩ := he t ht
    refine mem_filter.mpr ⟨hm,Q.1-P.1,by simp [Int.ModEq],?_⟩
    rw [hu,hv]
    convert scale_eq hj.le eq using 1
    ring
  have hb := card_le_card sub
  rw [hw] at hb
  unfold Frame.w
  exact_mod_cast hb

lemma bx_first (hp : p.Prime) (k : ℕ) (hj : j < a)
    (h : Agree (p^j) P Q) (hx : z p (j+1) ∣ Q.1-P.1) (hy : ¬ z p (j+1) ∣ Q.2-P.2) :
    (p:ℝ)^j ≤ (bx p a k).w P Q := by
  simp only [Agree,Nat.cast_pow] at h
  change _ ≤ ((room p a k P Q).card:ℝ)
  exact_mod_cast room_lower (k:=k) hp hj h.2 hy hx


def Frame.both (A B : Frame m n) : Frame m n where
  Idx := A.Idx ⊕ B.Idx
  dirs := A.dirs.disjSum B.dirs
  hits P Q := (A.hits P Q).disjSum (B.hits P Q)
  sub := by
    intro P Q t ht
    rcases mem_disjSum.mp ht with ⟨v,h,rfl⟩|⟨v,h,rfl⟩
    · exact mem_disjSum.mpr (Or.inl ⟨_,A.sub P Q h,rfl⟩)
    · exact mem_disjSum.mpr (Or.inr ⟨_,B.sub P Q h,rfl⟩)
  joined := by
    intro P Q R t ht hu
    cases t with
    | inl t => exact A.joined _ _ _ t (by simpa using ht) (by simpa using hu)
    | inr t => exact B.joined _ _ _ t (by simpa using ht) (by simpa using hu)

lemma Frame.add_w (A B : Frame m n) (P Q : Pt) :
    (A.both B).w P Q = A.w P Q + B.w P Q := by
  simp only [Frame.both,Frame.w,card_disjSum,Nat.cast_add]

lemma bx_last (h : Agree (p^a) P Q) :
    (bx p a 0).hits P Q = (bx p a 0).dirs := by
  simp only [Agree,Nat.cast_pow] at h
  apply Subset.antisymm ((bx p a 0).sub P Q)
  intro t ht
  exact room_mem.mpr ⟨ht,0,
    by rw [mul_zero]; exact (Int.modEq_zero_iff_dvd.mpr h.1).symm,
    by rw [mul_zero]; exact (Int.modEq_zero_iff_dvd.mpr h.2).symm⟩

lemma both_lower (hp : p.Prime) (k : ℕ) (hj : j ≤ a) (h : Agree (p^j) P Q) :
    (p:ℝ)^j ≤ (ax p a k).w P Q + (bx p a k).w P Q := by
  induction hj using Nat.decreasingInduction with
  | self =>
    apply le_add_of_le_of_nonneg _ (by unfold Frame.w; positivity)
    rw [Frame.w,ax_last h,ax_size,Nat.cast_pow]
  | of_succ j hj ih =>
    by_cases hx : z p (j+1) ∣ Q.1-P.1
    · by_cases hy : z p (j+1) ∣ Q.2-P.2
      · have hh : Agree (p^(j+1)) P Q := by
          simp only [Agree,Nat.cast_pow]; exact ⟨hx,hy⟩
        exact le_trans (by exact_mod_cast Nat.pow_le_pow_right hp.pos (Nat.le_succ j)) (ih hh)
      · exact le_add_of_nonneg_of_le (by unfold Frame.w; positivity) (bx_first hp k hj h hx hy)
    · exact le_add_of_le_of_nonneg (ax_first hp k hj h hx) (by unfold Frame.w; positivity)

end
end TorusCount
