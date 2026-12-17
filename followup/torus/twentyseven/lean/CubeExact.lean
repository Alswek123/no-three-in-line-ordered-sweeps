import CubeTotal
import CubeWitness
import TorPrimitive

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

/-- Maximum for the cyclic-subgroup formulation. -/
theorem torus_27 : TorusSix.Exact 27 27 20 :=
  ⟨fun _ _ h => upper h,attained⟩

/-- Equivalent formulation with projections of primitive integer lines. -/
theorem projected_27 :
    (∀ S, Valid 27 27 S → NoThree 27 27 S → S.card ≤ 20) ∧
    (∃ S, Valid 27 27 S ∧ NoThree 27 27 S ∧ S.card = 20) := by
  simpa only [Exact,cap_iff] using torus_27

#print axioms Cube27.torus_27
#print axioms Cube27.projected_27

end Cube27
