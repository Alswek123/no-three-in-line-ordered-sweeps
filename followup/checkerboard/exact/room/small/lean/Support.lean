import Mixture
namespace Board
noncomputable section

def goodVertex (x : Vertex) : Prop :=
  0 ≤ ((negDiag x).sub l₁).lower ∧ 0 ≤ (r₂.sub (posDiag x)).lower

instance (x : Vertex) : Decidable (goodVertex x) := by unfold goodVertex; infer_instance

theorem cutOK : atoms.all (fun u =>
    decide (goodVertex u.a ∧ goodVertex u.b ∧ goodVertex u.c)) = true := by decide +kernel

def bounded (r : Root) (a : Vertex) :=
  0 ≤ ev r a.v ∧ -(A r) ≤ ev r (negDiag a)/180 ∧ ev r (posDiag a)/180 ≤ G r

theorem vertex_bound {x : Vertex} (r : Root) (hu : vertexRange r x)
    (hx : goodVertex x) : bounded r x := by
  have s := ev_nonneg r _ hx.1
  have t := ev_nonneg r _ hx.2
  rw [ev_sub] at s t
  have a : ev r l₁ / 180 = -(A r) := by norm_num [ev,l₁,A]; ring
  have d : ev r r₂ / 180 = G r := by norm_num [ev,r₂,G]; ring
  exact ⟨hu.2.1,by linarith only [a,s],by linarith only [t,d]⟩

def coord (r : Root) (u : Atom) (v : Vertex → Z) (s x : ℝ) :=
  line (ev r (v u.a)) (ev r (v u.b)) (ev r (v u.c)) s x / 180

theorem coord_bounds (r : Root) (u : Atom) (hu : u ∈ atoms) {x s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) s) :
    0 ≤ coord r u Vertex.v s x ∧ -(A r) ≤ coord r u negDiag s x ∧
    coord r u posDiag s x ≤ G r := by
  have hv : goodVertex u.a ∧ goodVertex u.b ∧ goodVertex u.c :=
    of_decide_eq_true ((List.all_eq_true.mp cutOK) u hu)
  obtain ⟨ha,hb,hc⟩ := in_square r u hu
  obtain ⟨a₀,a₁,a₂⟩ := vertex_bound r ha hv.1
  obtain ⟨b₀,b₁,b₂⟩ := vertex_bound r hb hv.2.1
  obtain ⟨c₀,c₁,c₂⟩ := vertex_bound r hc hv.2.2
  have X := hx.1
  have Y := sub_nonneg.mpr hx.2
  have Z := sub_nonneg.mpr hs.2
  unfold coord line
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_nonneg X a₀,mul_nonneg Y b₀,mul_nonneg Z c₀]
  · linarith only [mul_le_mul_of_nonneg_left a₁ X,mul_le_mul_of_nonneg_left b₁ Y,
      mul_le_mul_of_nonneg_left c₁ Z]
  · linarith only [mul_le_mul_of_nonneg_left a₂ X,mul_le_mul_of_nonneg_left b₂ Y,
      mul_le_mul_of_nonneg_left c₂ Z]

theorem coords_plus (r : Root) (u : Atom) (s x : ℝ) :
    coord r u posDiag s x = coord r u Vertex.u s x + coord r u Vertex.v s x := by
  simp only [coord,line,posDiag,ev_plus]
  ring

theorem coords_sub (r : Root) (u : Atom) (s x : ℝ) :
    coord r u negDiag s x = coord r u Vertex.u s x - coord r u Vertex.v s x := by
  simp only [coord,line,negDiag,ev_sub]
  ring

#print axioms Board.cutOK
end
end Board
