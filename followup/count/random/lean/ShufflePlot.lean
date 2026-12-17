import ShuffleProblem
import GrowthCost

open Finset
noncomputable section
namespace Reveal
namespace Shuffle

variable {n m : ℕ} {T : Finset (Site n)}

open scoped Classical in
def plots (T : Finset (Site n)) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ => ∀ x ∈ T, σ x.1 = x.2

theorem in_plot (σ : Equiv.Perm (Fin n)) :
    σ ∈ plots T ↔ ∀ x ∈ T, σ x.1 = x.2 := by
  simp [plots]

/-- Once the prescribed values are fixed, the remaining permutation
is determined by its action on the complementary rows. -/
theorem completions (T : Finset (Site n)) :
    (plots T).card ≤ (n - T.card).factorial := by
  rcases (plots T).eq_empty_or_nonempty with h|⟨π,hπ⟩
  · simp [h]
  let R := T.image Prod.fst
  have row_count : R.card = T.card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext hxy (by rw [← (in_plot π).mp hπ x hx,← (in_plot π).mp hπ y hy,hxy])
  have fix (σ : ↥(plots T)) (i : Fin n) (hi : i ∈ R) :
      ((σ.val).trans π.symm) i = i := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    change π.symm (σ.val x.1) = x.1
    rw [(in_plot σ.val).mp σ.property x hx,← (in_plot π).mp hπ x hx,Equiv.symm_apply_apply]
  have keep (σ : ↥(plots T)) (i : Fin n) :
      i ∈ Rᶜ ↔ ((σ.val).trans π.symm) i ∈ Rᶜ := by
    rw [mem_compl,mem_compl]
    apply not_congr
    constructor
    · intro h
      rwa [fix σ i h]
    · intro h
      have eq := ((σ.val).trans π.symm).injective (fix σ _ h)
      rwa [eq] at h
  let trim : ↥(plots T) → Equiv.Perm ↥(Rᶜ) :=
    fun σ => Equiv.Perm.subtypePerm ((σ.val).trans π.symm) (keep σ)
  have htrim : Function.Injective trim := by
    intro σ τ h
    apply Subtype.ext
    apply Equiv.ext
    intro i
    apply π.symm.injective
    change ((σ.val).trans π.symm) i = ((τ.val).trans π.symm) i
    by_cases hi : i ∈ R
    · rw [fix σ i hi,fix τ i hi]
    · exact congrArg Subtype.val (DFunLike.congr_fun h (⟨i,mem_compl.mpr hi⟩ : ↥(Rᶜ)))
  have h := Fintype.card_le_of_injective trim htrim
  simpa only [Fintype.card_perm,Fintype.card_coe,card_compl,Fintype.card_fin,row_count] using h

open scoped Classical in
def caps (n m : ℕ) : Finset (Finset (Site n)) :=
  (univ.powersetCard m).filter legalSet

theorem in_caps (T : Finset (Site n)) :
    T ∈ caps n m ↔ T.card = m ∧ legalSet T := by
  simp [caps]

theorem cover_plot (n m : ℕ) :
    winners n m ⊆ (caps n m).biUnion plots := by
  classical
  intro σ h
  obtain ⟨T,hm,hl,hσ⟩ := (mem_filter.mp h).2
  obtain ⟨U,hU⟩ := powersetCard_nonempty.mpr hm
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp hU
  exact mem_biUnion.mpr ⟨U,(in_caps U).mpr ⟨eq, fun r hr x hx y hy =>
    hl r (sub hr) x (sub hx) y (sub hy)⟩,(in_plot σ).mpr fun x hx => hσ x (sub hx)⟩

theorem winner_count (n m : ℕ) :
    (winners n m).card ≤ (caps n m).card * (n-m).factorial := by
  refine (card_le_card (cover_plot n m)).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _T ∈ caps n m, (n-m).factorial := by
      apply sum_le_sum
      intro T hT
      simpa only [((in_caps T).mp hT).1] using completions T
    _ = _ := by simp

end Shuffle
end Reveal
