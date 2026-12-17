import SqBase

/-! Four nested sets, from one coordinate to the residue cells. -/
namespace TorusPower
open TorusSix Finset
namespace Square
variable {p : ℕ} {P Q R A B : Pt} {S T : Board} {s t : ℤ}


def band (S : Board) (p : ℕ) (P : Pt) : Board :=
  S.filter (fun Q => Q.2%p = P.2%p)

def groupX (S : Board) (p : ℕ) (P : Pt) : Board :=
  S.filter (fun Q => Q.1%z p 2 = P.1%z p 2)

def cell (S : Board) (p : ℕ) (P : Pt) : Board :=
  (band S p P).filter (fun Q => Q.1%z p 3 = P.1%z p 3)

lemma bmem : Q ∈ band S p P ↔ Q ∈ S ∧ (p:ℤ) ∣ Q.2-P.2 := by
  rw [band,mem_filter,← Int.modEq_iff_dvd]
  exact and_congr_right fun _ => eq_comm

lemma gmem : Q ∈ groupX S p P ↔ Q ∈ S ∧ z p 2 ∣ Q.1-P.1 := by
  rw [groupX,mem_filter,← Int.modEq_iff_dvd]
  exact and_congr_right fun _ => eq_comm

lemma cmem : Q ∈ cell S p P ↔ Q ∈ band S p P ∧ z p 3 ∣ Q.1-P.1 := by
  rw [cell,mem_filter,← Int.modEq_iff_dvd]
  exact and_congr_right fun _ => eq_comm

lemma selfB (hP : P ∈ S) : P ∈ band S p P := mem_filter.mpr ⟨hP,rfl⟩

lemma selfC (hP : P ∈ S) : P ∈ cell S p P := mem_filter.mpr ⟨selfB hP,rfl⟩

lemma selfG (hP : P ∈ S) : P ∈ groupX S p P := mem_filter.mpr ⟨hP,rfl⟩

lemma gsub : groupX S p P ⊆ S := filter_subset _ _
lemma bsub : band S p P ⊆ S := filter_subset _ _
lemma csub : cell S p P ⊆ band S p P := filter_subset _ _

lemma eq_b (e : Q ∈ band S p P) : band S p Q = band S p P := by
  unfold band; rw [(mem_filter.mp e).2]

lemma eq_c (e : Q ∈ cell S p P) : cell S p Q = cell S p P := by
  unfold cell; rw [eq_b (csub e),(mem_filter.mp e).2]

lemma eq_g (e : Q ∈ groupX S p P) : groupX S p Q = groupX S p P := by
  unfold groupX; rw [(mem_filter.mp e).2]

lemma Scheme.bsubg (h : Scheme p S) (hP : P ∈ S) : band S p P ⊆ groupX S p P := by
  intro Q he
  obtain ⟨hq,hy⟩ := bmem.mp he
  exact gmem.mpr ⟨hq,h.gap P hP Q hq 1 (by simpa [z] using hy)⟩

def lifts (p : ℕ) (s : ℤ) := (box p 2).filter (fun t => t%p = s%p)

lemma lmem : t ∈ lifts p s ↔ t ∈ box p 2 ∧ (p:ℤ) ∣ t-s := by
  rw [lifts,mem_filter,← Int.modEq_iff_dvd]
  exact and_congr_right fun _ => eq_comm

lemma lifts_card (hp : p.Prime) (s : ℤ) : (lifts p s).card = p := by
  have hp' : 0 < (p:ℤ) := Int.ofNat_pos.mpr hp.pos
  have hr := Int.emod_nonneg s hp'.ne'
  have hs := Int.emod_lt_of_pos s hp'
  have e : z p 2 = (p:ℤ)*p := sq _
  have hh : lifts p s = (Ico (0:ℤ) p).image (fun i => s%p+p*i) := by
    ext t
    constructor
    · intro ht
      obtain ⟨h1,h2⟩ := mem_filter.mp ht
      obtain ⟨l,u⟩ := mem_Ico.mp h1
      rw [e] at u
      exact mem_image.mpr ⟨t/p,mem_Ico.mpr ⟨Int.ediv_nonneg l hp'.le,
        Int.ediv_lt_of_lt_mul hp' u⟩,by rw [← h2,Int.emod_add_ediv]⟩
    · intro ht
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
      obtain ⟨h0,h1⟩ := mem_Ico.mp hi
      have he := (Int.ediv_emod_unique (a:=s%p+p*i) (r:=s%p) (q:=i) hp').mpr
        ⟨rfl,hr,hs⟩
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨add_nonneg hr (mul_nonneg hp'.le h0),
        by rw [e,← Int.ediv_lt_iff_lt_mul hp',he.1]; exact h1⟩,he.2⟩
  have hi : Function.Injective (fun i : ℤ => s%p+p*i) :=
    fun _ _ eq => mul_left_cancel₀ hp'.ne' (add_left_cancel eq)
  rw [hh,card_image_of_injective _ hi]
  simp

lemma Scheme.bsize (h : Scheme p S) (P : Pt) : (band S p P).card = p := by
  have e : (band S p P).image Prod.snd = lifts p P.2 := by
    ext t
    constructor
    · intro he
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp he
      exact mem_filter.mpr ⟨h.row_mem (bsub hQ),(mem_filter.mp hQ).2⟩
    · intro he
      obtain ⟨ht,hs⟩ := mem_filter.mp he
      rw [← h.rows] at ht
      obtain ⟨Q,hQ,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨Q,mem_filter.mpr ⟨hQ,hs⟩,rfl⟩
  have hi : Set.InjOn Prod.snd (band S p P : Set Pt) := fun _ hQ _ hR =>
    h.inj (bsub hQ) (bsub hR)
  rw [← card_image_of_injOn hi,e,lifts_card h.prime]

lemma Scheme.gsize (h : Scheme p S) (P : Pt) : p ∣ (groupX S p P).card := by
  let Y : Pt → ℤ := fun Q => Q.2%p
  rw [card_eq_sum_card_image Y]
  apply Finset.dvd_sum
  intro i hi
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hi
  have hh : (groupX S p P).filter (fun R => Y R = Y Q) = band S p Q := by
    ext R
    constructor
    · intro e
      obtain ⟨hr,he⟩ := mem_filter.mp e
      exact mem_filter.mpr ⟨gsub hr,he⟩
    · intro e
      have hr := h.bsubg (gsub hQ) e
      rw [eq_g hQ] at hr
      exact mem_filter.mpr ⟨hr,(mem_filter.mp e).2⟩
  rw [hh,h.bsize]

end Square
end TorusPower
