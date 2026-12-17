import SqBands
/-! Lower bounds for the number of directions used, with an equality case. -/
namespace TorusPower
open TorusSix Finset
namespace Square
variable {p : ℕ} {P Q R A B : Pt} {S T : Board} {s t : ℤ}


noncomputable def slots (p : ℕ) (A : Finset ℤ) (f : ℤ → Pt) (P Q : Pt) : Finset ℤ := by
  classical
  exact A.filter fun t => Shares p (f t).1 (f t).2 P Q

variable {D : Finset ℤ} {f : ℤ → Pt} {H J : Board}

lemma smem : s ∈ slots p D f P Q ↔ s ∈ D ∧ Shares p (f s).1 (f s).2 P Q := by
  classical
  exact mem_filter

def Count (p : ℕ) (S : Board) (P : Pt) (D : Finset ℤ) (f : ℤ → Pt) (n : ℕ) : Prop :=
  n ≤ D.card ∧ (D.card ≤ n → ∀ t ∈ D, ∃ Q ∈ S, P ≠ Q ∧ Shares p (f t).1 (f t).2 P Q)

lemma lower_count (h : Scheme p S) (hP : P ∈ S)
    (hH : H ⊆ S) (hJ : J ⊆ S) (hn : P ∉ H) (hm : P ∉ J) (hd : Disjoint H J)
    (h1 : ∀ Q ∈ H, 1 ≤ (slots p D f P Q).card)
    (h2 : ∀ Q ∈ J, p ≤ (slots p D f P Q).card) :
    Count p S P D f (H.card+p*J.card) := by
  let F := slots p D f P
  have hs : H ∪ J ⊆ S := union_subset hH hJ
  have he (Q : Pt) (hQ : Q ∈ H ∪ J) : P ≠ Q := by
    rintro rfl
    exact (mem_union.mp hQ).elim hn hm
  have hi : (↑(H ∪ J) : Set Pt).PairwiseDisjoint F := by
    intro Q hQ R hR ne
    apply Finset.disjoint_left.mpr
    intro l hl hg
    exact ne (unique h.cap hP (hs hQ) (hs hR) (he Q hQ) (he R hR)
      (smem.mp hl).2 (smem.mp hg).2)
  have sub : (H ∪ J).biUnion F ⊆ D := by
    intro l hl
    obtain ⟨Q,_,hl'⟩ := mem_biUnion.mp hl
    exact (smem.mp hl').1
  have hb : H.card+p*J.card ≤ ((H ∪ J).biUnion F).card := by
    rw [card_biUnion hi,sum_union hd]
    have hu := Nat.add_le_add (sum_le_sum h1) (sum_le_sum h2)
    simpa only [sum_const,smul_eq_mul,mul_one,mul_comm J.card p] using hu
  refine ⟨hb.trans (card_le_card sub),?_⟩
  intro eq t ht
  have et := eq_of_subset_of_card_le sub (eq.trans hb)
  obtain ⟨Q,hQ,hu⟩ := mem_biUnion.mp (show t ∈ (H ∪ J).biUnion F by rwa [et])
  exact ⟨Q,hs hQ,he _ hQ,(smem.mp hu).2⟩

def near (p : ℕ) (t : ℤ) : Pt := (p,t)
def far (p : ℕ) (t : ℤ) : Pt := (z p 2*t,1)

def near_count (p : ℕ) (S : Board) (P : Pt) : ℕ :=
  (S \ groupX S p P).card + p*(band S p P \ cell S p P).card

def far_count (p : ℕ) (S : Board) (P : Pt) : ℕ :=
  (groupX S p P \ band S p P).card + p*((cell S p P).erase P).card

lemma row_order (h : Scheme p S) (hP : P ∈ S) (hQ : Q ∈ S) (ne : P ≠ Q) :
    ¬ z p 2 ∣ Q.2-P.2 :=
  fun e => ne (h.inj hP hQ (small (h.row_mem hP) (h.row_mem hQ) (Int.modEq_iff_dvd.mpr e)))

lemma near_unit (hp : p.Prime) (h : (p:ℤ) ∣ Q.1-P.1)
    (h2 : ¬ z p 2 ∣ Q.1-P.1) (hy : ¬ (p:ℤ) ∣ Q.2-P.2) :
    1 ≤ (slots p (units p 2) (near p) P Q).card := by
  obtain ⟨u,he,hu⟩ := exact_factor (p:=p) (j:=1) (by simpa [z] using h) h2
  obtain ⟨t,ht,eq⟩ := invert hp hu 2 (Q.2-P.2)
  have nt : ¬ (p:ℤ) ∣ t := by
    intro e
    exact hy ((left_dvd eq (p_dvd p (by decide))).mp (dvd_mul_of_dvd_left e _))
  exact card_pos.mpr ⟨t,smem.mpr ⟨mem_units.mpr ⟨ht,nt⟩,u,
    by simp [he,near,z,Int.ModEq],eq⟩⟩

lemma near_multiple (hp : p.Prime) (h : z p 2 ∣ Q.1-P.1)
    (h2 : ¬ z p 3 ∣ Q.1-P.1) (hy : (p:ℤ) ∣ Q.2-P.2)
    (hn : ¬ z p 2 ∣ Q.2-P.2) :
    p ≤ (slots p (units p 2) (near p) P Q).card := by
  obtain ⟨v,ex,hv⟩ := exact_factor (p:=p) (j:=2) h h2
  obtain ⟨u,ey,hu⟩ := exact_factor (p:=p) (j:=1) (by simpa [z] using hy) hn
  obtain ⟨W,hw,hW⟩ := many_roots (p:=p) (j:=1) (a:=2) (y:=u) hp (by decide) hv
  rw [pow_one] at hw
  refine hw.ge.trans (card_le_card ?_)
  intro t ht
  obtain ⟨m,e,d⟩ := hW t ht
  apply smem.mpr
  refine ⟨mem_units.mpr ⟨m,mt d.mp hu⟩,z p 1*v,?_,?_⟩
  · rw [ex]
    change (p:ℤ)*(z p 1*v) ≡ z p 2*v [ZMOD _]
    simp only [z,pow_one,sq,mul_assoc,Int.ModEq.refl]
  · rw [ey]
    change t*(z p 1*v) ≡ _ [ZMOD _]
    rw [mul_left_comm]
    exact scale_eq (a:=2) (by decide) e

lemma Scheme.near (h : Scheme p S) (hP : P ∈ S) :
    Count p S P (units p 2) (Square.near p) (near_count p S P) := by
  have hb := h.bsubg hP
  apply lower_count h hP sdiff_subset (Subset.trans sdiff_subset bsub)
    (fun e => (mem_sdiff.mp e).2 (selfG hP)) (fun e => (mem_sdiff.mp e).2 (selfC hP))
  · exact disjoint_left.mpr fun _ h1 h2 =>
      (mem_sdiff.mp h1).2 (hb (mem_sdiff.mp h2).1)
  · intro Q hQ
    obtain ⟨e,n⟩ := mem_sdiff.mp hQ
    apply near_unit h.prime
    · simpa [z] using h.gap P hP Q e 0 (by simp [z])
    · exact fun g => n (gmem.mpr ⟨e,g⟩)
    · exact fun g => n (hb (bmem.mpr ⟨e,g⟩))
  · intro Q hQ
    obtain ⟨e,n⟩ := mem_sdiff.mp hQ
    have ne : P ≠ Q := fun he => n (he ▸ selfC hP)
    exact near_multiple h.prime (gmem.mp (hb e)).2
      (fun d => n (cmem.mpr ⟨e,d⟩)) (bmem.mp e).2 (row_order h hP (bsub e) ne)

end Square
end TorusPower
