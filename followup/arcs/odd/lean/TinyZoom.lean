import TinyCosets

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}
variable {a c d e r : PG F}

variable {A B D : Finset F}

def zoom {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) : Projectivity F where
  f x := (u*x.1,u*v*x.2.1,x.2.2)
  inj := by
    rintro ⟨x,y,z⟩ ⟨i,j,k⟩ e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (mul_left_cancel₀ hu e.1)
      (Prod.ext (mul_left_cancel₀ (mul_ne_zero hu hv) e.2.1) e.2.2)
  scale := by intro t p;ext <;> simp <;> ring
  add := by intro t p;ext <;> simp [mul_add]

omit [Fintype F] in
theorem zoom_triangle {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    (triangleSet A B D).image (zoom hu hv).act =
      triangleSet (A.image (fun x => u*v*x)) (B.image (fun y => u*y)) (D.image (fun z => v*z)) := by
  have ea : (zoom hu hv).act ∘ atX 0 = (atX 0) ∘ (fun x => u*v*x) := by
    funext x; simp [Function.comp_apply,Change.act,zoom,atX,normalize,rep]
  have eb : (zoom hu hv).act ∘ atY 0 = (atY 0) ∘ (fun y => u*y) := by
    funext x; simp [Function.comp_apply,Change.act,zoom,atY,normalize,rep]
  have ec : (zoom hu hv).act ∘ far = far ∘ (fun z => v*z) := by
    funext x
    simp [Function.comp_apply,Change.act,zoom,far,normalize,rep,hu]
    field_simp
    ring
  simp only [triangleSet,image_union,image_image,ea,eb,ec]

omit [Fintype F] in
theorem Avoid.scale (h : Avoid A B D) {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    Avoid (A.image (fun x => u*v*x)) (B.image (fun y => u*y)) (D.image (fun z => v*z)) := by
  have n := mul_ne_zero hu hv
  refine ⟨(card_image_of_injective _ (fun _ _ => mul_left_cancel₀ n)).trans h.a,
    (card_image_of_injective _ (fun _ _ => mul_left_cancel₀ hu)).trans h.b,
    (card_image_of_injective _ (fun _ _ => mul_left_cancel₀ hv)).trans h.d,?_,?_,?_,?_⟩
  · simp [n,mul_eq_zero,hu,hv,h.na]
  · simp [hu,mul_eq_zero,h.nb]
  · simp [hv,mul_eq_zero,h.nd]
  intro x hx y hy z hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hz
  intro e
  exact mul_ne_zero n (h.miss a ha c hc d hd) (by linear_combination e)

/-- The canonical nine points, with the three cube roots of unity on
the three sides of the coordinate triangle. -/
def exceptional (F : Type*) [Field F] [Fintype F] :=
  triangleSet (roots F) (roots F) (roots F)

theorem Sides.standard (h : Sides S a c d) :
    ∃ U : Projectivity F, S.image U.act = exceptional F := by
  obtain ⟨T,A,B,D,r,e⟩ := h.axes
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by rw [r.b];decide)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < D.card by rw [r.d];decide)
  have ny : y ≠ 0 := fun t => r.nb (t ▸ hy)
  have nz : z ≠ 0 := fun t => r.nd (t ▸ hz)
  have u := inv_ne_zero ny
  have v := inv_ne_zero nz
  obtain ⟨i,j,k⟩ := (r.scale u v).standard h.q
    (mem_image.mpr ⟨y,hy,inv_mul_cancel₀ ny⟩) (mem_image.mpr ⟨z,hz,inv_mul_cancel₀ nz⟩)
  refine ⟨(zoom u v).after T,?_⟩
  have w : ((zoom u v).after T).act = (zoom u v).act ∘ T.act :=
    funext ((zoom u v).after_act T)
  rw [w,← image_image,e,zoom_triangle,i,j,k]
  rfl

end Small

end OddSecants
