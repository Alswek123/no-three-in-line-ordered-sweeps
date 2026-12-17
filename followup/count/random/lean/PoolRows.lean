import ShufflePlot
import ShuffleCost

open Finset
noncomputable section
namespace Reveal
namespace Shuffle

variable {n m r : ℕ} {g h : Fin n → Fin r → Fin n}

def pool (g : Fin n → Fin r → Fin n) : Finset (Site n) :=
  univ.image (fun x : Fin n × Fin r => (x.1,g x.1 x.2))

theorem pool_size (g : Fin n → Fin r → Fin n) :
    (pool g).card ≤ n*r := by
  unfold pool
  exact card_image_le.trans (by simp)

def fits (g : Fin n → Fin r → Fin n) (T : Finset (Site n)) :
    Finset (Fin n → Fin r) :=
  univ.filter fun f => ∀ x ∈ T, g x.1 (f x.1) = x.2

theorem fit_count (hg : ∀ i, Function.Injective (g i)) (T : Finset (Site n)) :
    (fits g T).card ≤ r^(n-T.card) := by
  rcases (fits g T).eq_empty_or_nonempty with e|⟨f,hf⟩
  · simp [e]
  let R := T.image Prod.fst
  have hf' := (mem_filter.mp hf).2
  have rows : R.card = T.card := by
    apply card_image_of_injOn
    intro x hx y hy e
    exact Prod.ext e (by rw [← hf' x hx,← hf' y hy,e])
  let trim : ↥(fits g T) → (↥(Rᶜ) → Fin r) := fun a i => a.val i.val
  have htrim : Function.Injective trim := by
    intro a b e
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ R
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      exact hg x.1 (((mem_filter.mp a.property).2 x hx).trans
        ((mem_filter.mp b.property).2 x hx).symm)
    · exact congrFun e (⟨i,mem_compl.mpr hi⟩ : ↥(Rᶜ))
  have a := Fintype.card_le_of_injective trim htrim
  simpa only [Fintype.card_fun,Fintype.card_coe,card_compl,Fintype.card_fin,rows] using a

def options (g : Fin n → Fin r → Fin n) (m : ℕ) :=
  (caps n m).filter fun T => T ⊆ pool g

theorem eligible {f : Fin n → Fin r} {T : Finset (Site n)}
    (hm : m ≤ T.card) (hl : legalSet T) (hf : ∀ x ∈ T, g x.1 (f x.1) = x.2) :
    f ∈ (options g m).biUnion (fits g) := by
  obtain ⟨U,hU⟩ := powersetCard_nonempty.mpr hm
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hU
  have a : U ∈ caps n m := (in_caps U).mpr ⟨eq,fun z hz x hx y hy =>
    hl z (sub hz) x (sub hx) y (sub hy)⟩
  have b : U ⊆ pool g := by
    intro x hx
    exact mem_image.mpr ⟨(x.1,f x.1), mem_univ _, Prod.ext rfl (hf x (sub hx))⟩
  exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨a,b⟩,
    mem_filter.mpr ⟨mem_univ _,fun x hx => hf x (sub hx)⟩⟩

theorem slot_count (hg : ∀ i, Function.Injective (g i)) :
    ((options g m).biUnion (fits g)).card ≤ (options g m).card * r^(n-m) := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _T ∈ options g m, r^(n-m) := by
      apply sum_le_sum
      intro T hT
      simpa only [((in_caps T).mp (mem_filter.mp hT).1).1] using fit_count hg T
    _ = _ := by simp

theorem two_slots (g h : Fin n → Fin r → Fin n) (m : ℕ) :
    shifts g h (2*m) ⊆
      (options g m).biUnion (fits g) ∪ (options h m).biUnion (fits h) := by
  classical
  intro f hf
  obtain ⟨T,hT,hl,hf'⟩ := (mem_filter.mp hf).2
  let P := fun x : Site n => g x.1 (f x.1) = x.2
  have cov : T ⊆ T.filter P ∪ T.filter (fun x => ¬ P x) := by
    intro x hx
    by_cases e : P x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,e⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,e⟩)
  have split := (card_le_card cov).trans (card_union_le _ _)
  by_cases hc : m ≤ (T.filter P).card
  · exact mem_union.mpr (Or.inl (eligible hc (fun z hz x hx y hy =>
      hl z (mem_filter.mp hz).1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
        fun x hx => (mem_filter.mp hx).2))
  · have hd : m ≤ (T.filter (fun x => ¬ P x)).card := by omega
    exact mem_union.mpr (Or.inr (eligible hd (fun z hz x hx y hy =>
      hl z (mem_filter.mp hz).1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
        fun x hx => (hf' x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2))

end Shuffle
end Reveal
