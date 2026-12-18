import Powers
import Primal

namespace Board
noncomputable section

def ways (n : ℕ) : ℝ := ((n:ℝ)+2)*(n+1)/2

/-- n-th Dirichlet(1,1,1) moment formula on each uniform triangle,
including its probability. The stored projected coordinates are 180 times
the coordinates in the paper. -/
def term (r : Root) (n : ℕ) (f : Vertex → Z) (t : Atom) : ℝ :=
  let a := ev r (f t.a)
  let b := ev r (f t.b)
  let c := ev r (f t.c)
  prob r t * (H₃ a b c n / (ways n * 180^n))

def moment (r : Root) (n : ℕ) (f : Vertex → Z) :=
  (atoms.map (term r n f)).sum

def spanMoment (n : ℕ) (l u : ℝ) :=
  (u^(n+1) - l^(n+1))/((n:ℝ)+1)

def norm (n : ℕ) : ℝ := total * (ways n * 180^n)

variable (r : Root) (n : ℕ)

theorem moment_scale (f : Vertex → Z) :
    moment r n f = (atoms.map (test r (powerDD (n+2)) f)).sum / norm n := by
  unfold moment
  generalize atoms = ts
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons,ih,add_div]
    congr 1
    simp only [term,prob,test,hh,norm]
    ring

theorem jump_scale (l u : ℝ) :
    unitMass * jump (powerDD (n+2)) l u / norm n =
      spanMoment n (l/180) (u/180) := by
  have hd : (0:ℝ) < unitMass := by exact_mod_cast scaleOK
  simp only [jump,power_g (n+1),Nat.cast_succ,spanMoment,norm,total,ways]
  rw [div_pow,div_pow,pow_succ (180:ℝ)]
  field_simp
  ring

theorem axis_moment (f : Vertex → Z)
    (ok : empty (accumulate (proj f) atoms (axial unitMass)) = true) :
    moment r n f = 1 / ((n:ℝ)+1) := by
  rw [moment_scale,axial_identity r _ f ok,jump_scale]
  norm_num [spanMoment]

def A (r : Root) := (30 + 45*r.t + 5*r.t^2)/90
def G (r : Root) := (150 - 15*r.t - 5*r.t^2)/90
def gap (r : Root) := r.t/6

theorem diagonal_moment :
    moment r n posDiag + moment r n negDiag =
      spanMoment n (-(A r)) (-(gap r)) + spanMoment n (gap r) (G r) := by
  rw [moment_scale,moment_scale,← add_div,← List.sum_map_add,diag_identity,
      mul_add,add_div,jump_scale,jump_scale]
  have a : ev r l₁ / 180 = -(A r) := by norm_num [ev,l₁,A]; ring
  have b : ev r r₁ / 180 = -(gap r) := by norm_num [ev,r₁,gap]; ring
  have c : ev r l₂ / 180 = gap r := by norm_num [ev,l₂,gap]; ring
  have d : ev r r₂ / 180 = G r := by norm_num [ev,r₂,G]; ring
  rw [a,b,c,d]

/-- A single certificate with strictly positive probability weights,
nondegenerate triangles inside the square and all three moment sequences.
Quantification over n is unbounded. -/
theorem allMoments :
    atoms.length = 107 ∧ (atoms.map (prob r)).sum = 1 ∧
    (∀ u ∈ atoms, 0 < prob r u ∧
      (vertexRange r u.a ∧ vertexRange r u.b ∧ vertexRange r u.c) ∧
      (ev r u.b.u-ev r u.a.u)*(ev r u.c.v-ev r u.a.v) -
      (ev r u.c.u-ev r u.a.u)*(ev r u.b.v-ev r u.a.v) ≠ 0) ∧
    ∀ j : ℕ, moment r j Vertex.u = 1/((j:ℝ)+1) ∧
      moment r j Vertex.v = 1/((j:ℝ)+1) ∧
      moment r j posDiag + moment r j negDiag =
      spanMoment j (-(A r)) (-(gap r)) + spanMoment j (gap r) (G r) := by
  exact ⟨countOK,probabilities_sum r,
    fun u hu => ⟨probability_pos r u hu,in_square r u hu,nondegenerate r u hu⟩,
    fun j => ⟨axis_moment r j _ axisXOK,axis_moment r j _ axisYOK,diagonal_moment r j⟩⟩

#print axioms Board.rootExists
#print axioms Board.allMoments

end
end Board
