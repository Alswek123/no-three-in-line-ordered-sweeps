import CubeFine

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

variable {m : ℕ} {c s δ : F}

def hor (A : RowData S 0) (t v c : F) : F :=
  W none t ((A c).p (v+t*c))
theorem horizontal (h : Cap 27 27 S) (A : RowData S 0) (t v : F) :
    (∑ c, hor A t v c) ≠ 0 := by
  have g (c : F) : (A c).p (v+t*c) ∈ beam S none (0,0) t v := by
    refine in_box.mpr ⟨in_strip ((A c).mem _) rfl,?_⟩
    simp only [T,Z,Block.base_p,Block.digit,u,add_sub_cancel_right]
  rw [fsum]
  apply beam_triple h (g 0) (g 1) (g (-1)) <;> simp only [Block.base_p,u] <;> decide

theorem hor_eq (A : RowData S 0) (t v c : F) :
    hor A t v c = K v (t*c) + ((A c).g*(v+t*c)^2+(A c).k*(v+t*c)+(A c).w) -
      t*((A c).a*(v+t*c)^2+(A c).b*(v+t*c)+(A c).h) := by
  let p := (A c).p (v+t*c)
  have hp : (p.1:F) = c := congrArg Prod.fst ((A c).base_p _)
  have k : B p.2 = v+t*c := (A c).digit _
  have i := split_low p.1
  have j := split_low (tail p.2)
  rw [hp] at i
  change (tail p.2:F) = v+t*c at k
  rw [k] at j
  have e : tail p.2-R t*p.1 = R (v+t*c)-R t*R c + 3*(tail (tail p.2)-R t*tail p.1) := by
    linear_combination R t*i-j
  change B (tail p.2-R t*p.1) = _
  rw [e,b_step,Int.cast_sub,Int.cast_mul,r_cast,← (A c).poly,← (A c).eval]
  unfold K
  rw [r_mul]
  change B (R (v+t*c)-R t*R c) + ((A c).VY (v+t*c)-t*B p.1) = _
  ring

theorem hor_ks (t v : F) : ∑ c, K v (t*c) = -v*t^2 := by
  rw [fsum]
  revert t v
  decide

theorem horizontal_bad (h : Cap 27 27 S) (A : RowData S 0)
    (a : F) (ha : ∀ c, (A c).a = a) (hg : (∑ c, (A c).g) = 0) : False := by
  let u := ∑ c, (A c).k
  let w := 2*(∑ c, c*(A c).g) - ∑ c, (A c).b
  have expr (t v : F) : ∑ c, hor A t v c = (∑ c, hor A t 0 c) + (u+w*t+(-1)*t^2)*v := by
    simp_rw [hor_eq,ha,sum_sub_distrib,sum_add_distrib,hor_ks]
    unfold u w
    rw [fsum] at hg
    simp only [fsum]
    linear_combination (norm := fring) v^2*hg
  have f (t : F) : u+w*t+(-1)*t^2 = 0 := by
    have g : ∀ v, (∑ c, hor A t 0 c) + (u+w*t+(-1)*t^2)*v ≠ 0 :=
      fun v => (expr t v) ▸ horizontal h A t v
    have lim : ∀ a b : F, (∀ v, a+b*v ≠ 0) → b = 0 := by decide
    exact lim _ _ g
  exact (show (-1:F) ≠ 0 by decide) (coef u w (-1) f).2.2

end Cube27
