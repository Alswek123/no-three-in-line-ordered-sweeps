import PairOffsets

namespace PairTest
noncomputable section

variable {g : Grid} {e : Shape} {n : ℕ}

theorem normalize (s : Scheme g e n) (F : Values) :
    ∃ (p : Cubic) (u v w r : ℝ), Drops g e (F-offset p u v w r) := by
  obtain ⟨a,b,c,h⟩ := s.order
  obtain ⟨p,h₀,h₁,h₂,h₃⟩ := interpolate (F .right) a b c
  let u := F .x (startX g e)
  let v := F .y 0
  let w := F .left e.a - poly p e.a
  let r := (F .y (endY g e) - v + 2*p.d*(endY g e)^3) / endY g e
  have hr : r*endY g e = F .y (endY g e) - v + 2*p.d*(endY g e)^3 :=
    div_mul_cancel₀ _ h.ne'
  refine ⟨p,u+r*startX g e+2*poly p (startX g e),v,w,r,?_⟩
  intro k hk
  simp only [Grid.omitted,List.mem_cons,List.not_mem_nil,or_false] at hk
  have f := sites e s.ok
  unfold auxA at h₁
  unfold auxB at h₂
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [readKey,Pi.sub_apply,offset,f.x,f.z,f.y,f.a,f.c,f.d,h₀,h₁,h₂,h₃] <;>
    first | exact sub_eq_zero.mpr (by linarith only [hr]) | (unfold w;ring)

structure Proof (e : Shape) where
  xs : List Stick
  count : xs.length ≤ 30
  good : sound xs
  all : ∀ F, Meets xs e F

theorem proof_of_available (h : Available e) (h₀ : Moments e) (ht : ShortOK e) :
    Nonempty (Proof e) := by
  obtain ⟨g,n,⟨s⟩⟩ := has_scheme h
  have hs := full_sound s ht
  refine ⟨⟨full s,full_count s,hs,?_⟩⟩
  intro F
  obtain ⟨p,u,v,w,r,k⟩ := normalize s F
  exact offset_fix h₀ hs p u v w r (full_reduced s _ k)

theorem Proof.mass (p : Proof e) : (p.xs.map Stick.w).sum = 1 := by
  let F : Values := fun ch z => if ch = .x then -z else 0
  have he : collect p.xs F = (p.xs.map Stick.w).sum := by
    unfold collect
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have k (b : Bool) : side b ≠ .x := by cases b <;> decide
    simp [bill,F,k,neg_add_eq_sub]
    convert (p.good x hx).x using 2
  have h := p.all F
  unfold Meets at h
  rw [he] at h
  simpa [quota,F] using h

end
end PairTest
