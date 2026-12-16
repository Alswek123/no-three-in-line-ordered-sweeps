import PairLaws

namespace PairTest
noncomputable section

def reflected (e : Shape) : Shape := ⟨1-e.d,1-e.c,1-e.b,1-e.a⟩
theorem twice (e : Shape) : reflected (reflected e) = e := by
  simp [reflected]

def mirror (x : Stick) : Stick :=
  ⟨1-x.x,x.y,1-x.X,x.Y,!x.d,!x.s,x.w,-x.jx,x.jy,-x.jd,-x.js⟩

theorem mirror_good {x : Stick} (h : Balanced x) : Balanced (mirror x) := by
  constructor
  · exact h.pos
  · simp only [mirror]; linarith only [h.x]
  · exact h.y
  · simp only [mirror]; linarith only [h.d]
  · simp only [mirror]; linarith only [h.s]

def reflectF (F : Values) : Values
  | .x,z => - F .x (1-z)
  | .y,z => F .y z
  | .left,z => - F .right (1-z)
  | .right,z => - F .left (1-z)

theorem mirror_bill (F : Values) (x : Stick) :
    bill F (mirror x) = bill (reflectF F) x := by
  have a (b : Bool) (z : ℝ) : reflectF F (side b) z = -F (side (!b)) (1-z) := by
    cases b <;> rfl
  have s (u v : ℝ) : 1-u+v = 1-(u-v) := by ring
  have d (u v : ℝ) : 1-u-v = 1-(u+v) := by ring
  simp only [bill,mirror,a,s,d]
  simp only [reflectF]
  ring

theorem mirror_quota (e : Shape) (F : Values) :
    quota (reflected e) F = quota e (reflectF F) := by
  simp only [quota,reflected,reflectF,sub_zero,sub_self]
  ring

def Proof.mirrorProof {e : Shape} (p : Proof e) : Proof (reflected e) where
  xs := p.xs.map mirror
  count := by simpa using p.count
  good x h := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact mirror_good (p.good _ hu)
  all F := by
    unfold Meets collect
    rw [List.map_map,mirror_quota]
    have he : bill F ∘ mirror = bill (reflectF F) := funext (mirror_bill F)
    rw [he]
    exact p.all _

theorem Moments.reflect {e : Shape} (h : Moments e) : Moments (reflected e) := by
  constructor <;> simp only [reflected] <;> linarith only [h.mass,h.mean,h.second]

end
end PairTest
