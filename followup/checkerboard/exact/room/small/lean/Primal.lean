import Aggregation
import Finite

namespace Board
variable (r : Root) (F : DD)

theorem axial_identity (f : Vertex → Z)
    (ok : empty (accumulate (proj f) atoms (axial unitMass)) = true) :
    (atoms.map (test r F f)).sum = unitMass * jump F 0 180 := by
  have h := sum_eq r F (p:=test r F f) (fun _ => three_rep r F _ _ _ _)
    (target_rep r F unitMass (.of 0) (.of 180)) ok
  simpa using h

theorem diag_identity :
    (atoms.map (fun u => test r F posDiag u + test r F negDiag u)).sum =
    unitMass * (jump F (ev r l₁) (ev r r₁) + jump F (ev r l₂) (ev r r₂)) := by
  have rep : ∀ u, represents r F (diag u) (test r F posDiag u + test r F negDiag u) :=
    fun _ => append_rep r F (three_rep r F _ _ _ _) (three_rep r F _ _ _ _)
  have h := sum_eq r F rep (append_rep r F (target_rep r F unitMass l₁ r₁)
    (target_rep r F unitMass l₂ r₂)) diagOK
  rw [h]
  ring

def total : ℝ := (360:ℝ) * unitMass
noncomputable def prob (u : Atom) : ℝ := ev r u.mass / total

theorem total_pos : 0 < total := by
  have d : (0:ℝ) < unitMass := by exact_mod_cast scaleOK
  unfold total
  positivity

theorem mass_eq (xs : List Atom) : ev r (massSum xs) = (xs.map (fun t => ev r t.mass)).sum := by
  induction xs with
  | nil => simp [massSum]
  | cons x xs ih => simp [massSum,ih]

theorem probabilities_sum : (atoms.map (prob r)).sum = 1 := by
  have divsum (xs : List Atom) :
      (xs.map (prob r)).sum = (xs.map (fun u => ev r u.mass)).sum / total := by
    induction xs with
    | nil => simp
    | cons t ts ih => simp [ih,prob,add_div]
  rw [divsum,← mass_eq,totalOK,ev_of,Int.cast_mul,Int.cast_ofNat]
  exact div_self total_pos.ne'

theorem atom_good (u : Atom) (hu : u ∈ atoms) : good u := by
  exact of_decide_eq_true ((List.all_eq_true.mp supportOK) u hu)

theorem probability_pos (u : Atom) (hu : u ∈ atoms) : 0 < prob r u :=
  div_pos (ev_pos r _ (atom_good u hu).1) total_pos

def vertexRange (p : Vertex) :=
  ev r p.u ∈ Set.Icc (0:ℝ) 180 ∧ ev r p.v ∈ Set.Icc (0:ℝ) 180

theorem range_of_inside (p : Vertex) (hp : inside p) : vertexRange r p := by
  obtain ⟨a,b,c,d⟩ := hp
  have h₁ := ev_nonneg r _ c
  have h₂ := ev_nonneg r _ d
  simp only [ev_sub,ev_of,Int.cast_ofNat,sub_nonneg] at h₁ h₂
  exact ⟨⟨ev_nonneg r _ a,h₁⟩,⟨ev_nonneg r _ b,h₂⟩⟩

theorem in_square (u : Atom) (hu : u ∈ atoms) :
    vertexRange r u.a ∧ vertexRange r u.b ∧ vertexRange r u.c := by
  obtain ⟨_,x,y,z,_⟩ := atom_good u hu
  exact ⟨range_of_inside r _ x,range_of_inside r _ y,range_of_inside r _ z⟩

theorem nondegenerate (u : Atom) (hu : u ∈ atoms) :
    (ev r u.b.u - ev r u.a.u)*(ev r u.c.v - ev r u.a.v) -
    (ev r u.c.u - ev r u.a.u)*(ev r u.b.v - ev r u.a.v) ≠ 0 := by
  have ne : ev r (det u) ≠ 0 := by
    rcases (atom_good u hu).2.2.2.2 with h|h
    · exact (ev_pos r _ h).ne'
    · have hh := ev_pos r _ h
      rw [ev_neg] at hh
      exact (neg_pos.mp hh).ne
  simpa only [det,ev_sub,ev_mul] using ne

end Board
