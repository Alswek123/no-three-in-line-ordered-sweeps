import OddConcurrent
import OddUpper

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Pencil
variable {ι : Type*} [Fintype ι] (P : Pencil ι K)

theorem reindex (s : Finset ι) {i : ι} (hi : i ∉ s) :
    ∏ a ∈ P.A,∏ j ∈ P.bunch s i a,(P.L.line i - P.L.line j) =
      ∏ j ∈ s,(P.L.line i - P.L.line j) := by
  have h : ∀ j : ι, ∃ a : K, j ∈ s → a ∈ P.A ∧ P.val i a = P.val j a := by
    intro j
    by_cases hj : j ∈ s
    · obtain ⟨a,ha,he⟩ := P.meet (i:=i) (j:=j) (by rintro rfl;exact hi hj)
      exact ⟨a,fun _ => ⟨ha,he⟩⟩
    exact ⟨0,fun hm => False.elim (hj hm)⟩
  choose g hg using h
  have map : ∀ j ∈ s,g j ∈ P.A := fun j hj => (hg j hj).1
  refine Eq.trans ?_ (prod_fiberwise_of_maps_to map (fun j => P.L.line i-P.L.line j))
  apply prod_congr rfl
  intro a ha
  have eq : P.bunch s i a = s.filter fun j => g j = a := by
    apply filter_congr
    intro j hj
    have ij : i ≠ j := by rintro rfl;exact hi hj
    exact ⟨fun hs => P.L.root_unique ij (hg j hj).2 hs,fun h' => h' ▸ (hg j hj).2⟩
  rw [eq]

theorem divide_bunch (s : Finset ι) {i : ι} (hi : i ∉ s) (a : K) :
    (∏ j ∈ P.bunch s i a,(P.L.line i-P.L.line j)) ∣ (X-C a)^(P.bunch s i a).card := by
  rw [← prod_const]
  apply prod_dvd_prod_of_dvd
  intro j hj
  obtain ⟨hjs,hj⟩ := mem_filter.mp hj
  have ij : i ≠ j := by rintro rfl;exact hi hjs
  obtain ⟨c,hc,hf⟩ := Graphs.factor_linear (P.L.sep ij) (a:=a)
    (by rw [eval_sub];exact sub_eq_zero.mpr hj)
  rw [hf]
  exact (mul_dvd_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)).dvd (dvd_refl _)).trans
    (show 1 * (X-C a) ∣ X-C a by simp)

theorem compatible : P.data.Compatible := by
  intro s i hi g u ok
  change (∏ j ∈ s,(P.L.line i - P.L.line j)) ∣ P.data.err i g u
  rw [← P.reindex s hi]
  refine dvd_trans (b:=∏ a ∈ P.A,(X-C a)^(P.bunch s i a).card)
    (prod_dvd_prod_of_dvd _ _ (fun a _ => P.divide_bunch s hi a)) ?_
  refine prod_dvd_of_coprime ?_ (fun a ha => P.bunch_mult s hi ha ok)
  exact fun _ _ _ _ ne =>
    (isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow

theorem bound {e : ℕ} {g u : Bi K} (h : P.data.Least univ e g u) :
    e*(Fintype.card ι-e) ≤ 2 * ∑ i,(P.single i).card := by
  simpa only [card_univ] using P.data.degree_bound P.compatible h

end Pencil
end OddSecants
