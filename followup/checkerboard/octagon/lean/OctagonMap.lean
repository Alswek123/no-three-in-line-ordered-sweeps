import OctagonBoard

namespace CheckSquare
open Prellberg Prellberg.Conic
noncomputable section

variable {m n k : ℕ} {e : ℤ} {S : Finset Point}

theorem move {f : Point → Point} {T B : Finset Point}
    (inB : ∀ a ∈ T, f a ∈ B) (inj : Set.InjOn f ↑T)
    (d : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, det (f a) (f b) (f c) = 0 → det a b c = 0)
    (a : noThree T) : T.card ≤ most B := by
  rw [← Finset.card_image_of_injOn inj]
  refine bound (Finset.image_subset_iff.mpr inB) ?_
  intro x hx y hy z hz xy xz yz h
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hz
  exact a p hp q hq r hr (fun h => xy (congrArg f h)) (fun h => xz (congrArg f h))
    (fun h => yz (congrArg f h)) (d p hp q hq r hr h)

theorem shear_eq {a b : Point} (ha : (a.1+a.2)%2=e) (hb : (b.1+b.2)%2=e) :
    2*((shear n m b).1-(shear n m a).1) = (b.1-a.1)+(b.2-a.2) ∧
    2*((shear n m b).2-(shear n m a).2) = (b.1-a.1)-(b.2-a.2) := by
  unfold shear
  dsimp
  omega

theorem shear_member {a : Point} (ha : a ∈ cells n e) (c : inside n m a)
    (b : n+1 ≤ k) : shear n m a ∈ octagon m k := by
  simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at ha
  simp only [inside,abs_lt] at c
  simp only [octagon,square,shear,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico,abs_le]
  omega

theorem rotated (h : S ⊆ cells n e) (a : noThree S) (b : n+1 ≤ k) :
    (S.filter (inside n m)).card ≤ most (octagon m k) := by
  let T := S.filter (inside n m)
  have sub : T ⊆ S := Finset.filter_subset _ _
  have par (p : Point) (hp : p ∈ T) : (p.1+p.2)%2=e :=
    (Finset.mem_filter.mp (h (sub hp))).2
  refine move (f:=shear n m) (fun q hq =>
    shear_member (h (sub hq)) (Finset.mem_filter.mp hq).2 b) ?_ ?_ ?_
  · intro p hp q hq eq
    obtain ⟨s,t⟩ := shear_eq (n:=n) (m:=m) (par p hp) (par q hq)
    rw [eq] at s t
    exact Prod.ext (by omega) (by omega)
  · intro p hp q hq r hr eq
    obtain ⟨s,t⟩ := shear_eq (n:=n) (m:=m) (par p hp) (par q hq)
    obtain ⟨u,v⟩ := shear_eq (n:=n) (m:=m) (par p hp) (par r hr)
    have det2 : 2*det (shear n m p) (shear n m q) (shear n m r) = -det p q r := by
      unfold det
      apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
      rw [show ∀ a b c d : ℤ, 2*(2*(a*b-c*d))=2*a*(2*b)-2*c*(2*d) by intros; ring,
        s,t,u,v]
      ring
    rw [eq] at det2
    omega
  · intro p hp q hq r hr
    exact a p (sub hp) q (sub hq) r (sub hr)

theorem reverse_rotated (m k : ℕ) (hn : k+2 ≤ n) (he : e=0 ∨ e=1) :
    most (octagon m k) ≤ Dmono n e := by
  let j := (e-1+(m:ℤ))%2
  obtain ⟨T,h,a,c⟩ := isMax (octagon m k)
  rw [← c]
  change _ ≤ most (cells n e)
  refine move (f:=unfoldBoard m k j) ?_ ?_ ?_ a
  · intro p hp
    have b := (Finset.mem_filter.mp (h hp)).2
    simp only [abs_le] at b
    simp only [unfoldBoard,cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico]
    unfold j
    omega
  · intro p hp q hq eq
    simp only [unfoldBoard,Prod.mk.injEq] at eq
    exact Prod.ext (by omega) (by omega)
  intro p hp q hq r hr eq
  have d : det (unfoldBoard m k j p) (unfoldBoard m k j q) (unfoldBoard m k j r)
      = -2 * det p q r := by simp only [unfoldBoard,det]; ring
  rw [eq] at d
  omega
end
end CheckSquare
