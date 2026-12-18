import GridEquiv
import GridScale

/-! Equality of the two minima, with no restriction on the side length. -/
namespace GardnerBounds

theorem same_minimum (n : ℕ) : MCap.minimum n = Fifths.minMax n := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := Fifths.minMax_attained n
    have h : MCap.Maximal n (toPairs S) := maximal_iff.mp (by rwa [sites_pairs])
    exact (MCap.minimum_le h).trans_eq ((card_pairs S).trans hcard)
  · obtain ⟨T, hT, hcard⟩ := MCap.minimum_spec n
    apply Nat.sInf_le
    exact ⟨toSites T, maximal_iff.mpr hT, (card_sites T).trans hcard⟩

end GardnerBounds
