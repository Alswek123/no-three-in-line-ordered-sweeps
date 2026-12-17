import CubeOrbit

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-- Absence of any determinant divisible by 27 in an arbitrary integer board. -/
def AreaFree (S : Board) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ 27 ∣ det p q r

lemma area_implies_cap {S : Board} (h : AreaFree S) : Cap 27 27 S := by
  intro p hp q hq r hr pq pr qr l
  have g := necessary l
  have m : 27 ∣ modulus 27 p q r := by
    unfold modulus
    split <;> decide
  exact h _ hp _ hq _ hr pq pr qr (dvd_trans m g)

set_option maxHeartbeats 16000000 in
theorem area_witness : AreaFree example20.toFinset := by
  have h : ∀ p ∈ example20, ∀ q ∈ example20, ∀ r ∈ example20,
      p ≠ q → p ≠ r → q ≠ r → ¬ 27 ∣ det p q r := by decide
  simpa only [AreaFree,List.mem_toFinset] using h

theorem area_27 :
    (∀ S, AreaFree S → S.card ≤ 20) ∧
    (∃ S, Valid 27 27 S ∧ AreaFree S ∧ S.card = 20) := by
  refine ⟨fun _ h => upper (area_implies_cap h),example20.toFinset,?_,area_witness,?_⟩
  · intro p hp
    have v : good 27 example20 = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp v p (List.mem_toFinset.mp hp))
  · rw [List.toFinset_card_of_nodup (by decide)]
    rfl

#print axioms Cube27.area_27

end Cube27
