import LineProjection

/-! The same 21-segment probability measure supplies all four projections.
The support bounds are also needed to place this law in the folded board. -/
namespace Board.Lines
noncomputable section

def fits (p : Vertex) : Prop :=
  0 ≤ ((T.coord p).sub l₁).lower ∧ 0 ≤ (r₂.sub (S.coord p)).lower
instance (p : Vertex) : Decidable (fits p) := by unfold fits; infer_instance

theorem cuts : links.all (fun e => decide (fits e.a ∧ fits e.b)) = true := by
  decide +kernel

variable (r : Root)

theorem endpoint_range {p : Vertex} (h : inside p) (hp : fits p) :
    atPoint r (X.coord p) ∈ Set.Icc (0:ℝ) 1 ∧
    atPoint r (Y.coord p) ∈ Set.Icc (0:ℝ) 1 ∧
    -A r ≤ atPoint r (T.coord p) ∧ atPoint r (S.coord p) ≤ G r := by
  obtain ⟨a,b,c,d⟩ := h
  have h₁ := ev_nonneg r _ c
  have h₂ := ev_nonneg r _ d
  simp only [ev_sub,ev_of,Int.cast_ofNat,sub_nonneg] at h₁ h₂
  have hx := ev_nonneg r _ a
  have hy := ev_nonneg r _ b
  have ht := ev_nonneg r _ hp.1
  have hs := ev_nonneg r _ hp.2
  rw [ev_sub] at ht hs
  rw [← (endpoint_id r).1, ← (endpoint_id r).2.2.2]
  simp only [Set.mem_Icc,atPoint,X,Y]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith

theorem monotone_step {x y a b t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h : x ≤ a) (k : y ≤ b) :
    along x y t ≤ along a b t := by
  unfold along
  linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_right k ht.1]

theorem bounded {e : Link} (he : e ∈ links) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    sample r X e t ∈ Set.Icc (0:ℝ) 1 ∧ sample r Y e t ∈ Set.Icc (0:ℝ) 1 ∧
    -A r ≤ sample r T e t ∧ sample r S e t ≤ G r := by
  obtain ⟨_,a,b,_⟩ := valid_link e he
  have c : fits e.a ∧ fits e.b := of_decide_eq_true ((List.all_eq_true.mp cuts) e he)
  obtain ⟨⟨x,y⟩,⟨s,z⟩,l,h⟩ := endpoint_range r a c.1
  obtain ⟨⟨x',y'⟩,⟨s',z'⟩,l',h'⟩ := endpoint_range r b c.2
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩
  · simpa [sample,along] using monotone_step ht x x'
  · simpa [sample,along] using monotone_step ht y y'
  · simpa [sample,along] using monotone_step ht s s'
  · simpa [sample,along] using monotone_step ht z z'
  · simpa [sample,along] using monotone_step ht l l'
  · simpa [sample,along] using monotone_step ht h h'

def average (F : ℝ → ℝ → ℝ) : ℝ :=
  (links.map fun e => edgeMass r scale e *
    (∫ t in (0:ℝ)..1, F (sample r X e t) (sample r Y e t))).sum

/-- A single probability mixture on the unit square. The third equality is
for the sum of the two pushforwards, with no factor 1/2. -/
theorem twenty_one :
    links.length = 21 ∧ (∀ e ∈ links, 0 < edgeMass r scale e) ∧
    (links.map (edgeMass r scale)).sum = 1 ∧
    (∀ e ∈ links, ∀ t ∈ Set.Icc (0:ℝ) 1, sample r X e t ∈ Set.Icc (0:ℝ) 1 ∧
      sample r Y e t ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ f : ℝ → ℝ, Continuous f →
      average r (fun x _ => f x) = (∫ x in (0:ℝ)..1, f x) ∧
      average r (fun _ y => f y) = (∫ x in (0:ℝ)..1, f x) ∧
      average r (fun x y => f (x+y)) + average r (fun x y => f (x-y)) =
        (∫ x in (-A r)..(-gap r), f x) + (∫ x in gap r..G r, f x) := by
  refine ⟨count,mass_pos r,unit_mass r,?_,?_⟩
  · exact fun _ h _ ht => ⟨(bounded r h ht).1,(bounded r h ht).2.1⟩
  intro f hf
  obtain ⟨hx,hy,hz⟩ := continuous_projections r f hf
  refine ⟨hx,hy,?_⟩
  unfold mixture bill at hz
  simp_rw [sum_coord,diff_coord] at hz
  exact hz

#print axioms Board.Lines.twenty_one
end
end Board.Lines
