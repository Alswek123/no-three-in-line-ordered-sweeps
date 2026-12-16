import RankLift

/-! Uniqueness among arbitrary real coefficients on this fixed
list of marked triangles. All three profiles use continuous tests. -/
namespace Board.Rank
open Matrix
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

abbrev Weights := Idx → ℝ

def supplied (r : Root) : Weights := fun i => prob r (entry i)

def mix (r : Root) (w : Weights) (f : Vertex → Z) (g : Obs) : ℝ :=
  ∑ i, w i * triangle r f (entry i) g

def Fits (r : Root) (w : Weights) : Prop :=
  ∀ g : ℝ → ℝ, Continuous g →
    mix r w Vertex.u g = (∫ x in (0:ℝ)..1, g x) ∧
    mix r w Vertex.v g = (∫ x in (0:ℝ)..1, g x) ∧
    mix r w posDiag g + mix r w negDiag g =
      (∫ x in (-A r)..(-gap r), g x) + (∫ x in gap r..G r, g x)

theorem mix_eq (r : Root) (f : Vertex → Z) (g : Obs) :
    mix r (supplied r) f g = mixture r f g := by
  unfold mixture combine
  rw [← of_entries,List.map_ofFn,List.sum_ofFn]
  rfl

theorem supplied_fits (r : Root) : Fits r (supplied r) := by
  intro g hg
  simp only [mix_eq]
  exact continuous_projections r g hg

theorem moment_column (r : Root) (w : Weights) (f : Vertex → Z) (n : ℕ) :
    (∑ i, w i * single r f (entry i) n) =
      mix r w f (fun x => x^n) * (ways n * 90^n) := by
  have e : ways n * 90^n ≠ 0 := by unfold ways; positivity
  rw [mix,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [triangle,simplex,fiber,simplex_formula,single]
  rw [mul_assoc,div_mul_cancel₀ _ e]

theorem column_eq (r : Root) (w z : Weights) (hw : Fits r w) (hz : Fits r z)
    (s : Test) :
    (∑ i, w i * column r (entry i) s) = ∑ i, z i * column r (entry i) s := by
  obtain ⟨k,n⟩ := s
  have cont : Continuous (fun x : ℝ => x^n) := continuous_id.pow n
  obtain ⟨wx,wy,wd⟩ := hw _ cont
  obtain ⟨zx,zy,zd⟩ := hz _ cont
  cases k with
  | x => simp only [column,moment_column,wx,zx]
  | y => simp only [column,moment_column,wy,zy]
  | both =>
    simp only [column,mul_add,Finset.sum_add_distrib,moment_column]
    rw [← add_mul,← add_mul,wd,zd]

theorem identified (r : Root) (ok : IsUnit (profiles r)) (w z : Weights)
    (hw : Fits r w) (hz : Fits r z) : w = z := by
  apply Matrix.vecMul_injective_of_isUnit ok
  funext j
  exact column_eq r w z hw hz (probe j)

end
end Board.Rank
