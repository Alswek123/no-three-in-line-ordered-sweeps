import Data
namespace Board

set_option maxHeartbeats 180000000
set_option maxRecDepth 45000

theorem countOK : atoms.length = 107 := by decide +kernel
theorem scaleOK : 0 < unitMass := by decide +kernel
theorem totalOK : massSum atoms = Z.of (360 * unitMass) := by decide +kernel
theorem supportOK : atoms.all (fun t => decide (good t)) = true := by decide +kernel
theorem axisXOK : empty (accumulate (proj Vertex.u) atoms (axial unitMass)) = true :=
  by decide +kernel
theorem axisYOK : empty (accumulate (proj Vertex.v) atoms (axial unitMass)) = true :=
  by decide +kernel
theorem diagOK : empty (accumulate diag atoms (pooled unitMass)) = true :=
  by decide +kernel

#print axioms countOK
#print axioms scaleOK
#print axioms totalOK
#print axioms supportOK
#print axioms axisXOK
#print axioms axisYOK
#print axioms diagOK

end Board
