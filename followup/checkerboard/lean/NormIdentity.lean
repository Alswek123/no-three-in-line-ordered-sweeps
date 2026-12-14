import Volume
import Bias

namespace Board.Cubic
noncomputable section

def main (t a b c : ℝ) := a*t^2+b*t+c
def rest (t b c : ℝ) := b^2*(t^2-24)-b*c*t+c^2

def cube (a b c : ℝ) :=
  196*a^3+336*a^2*b+576*a^2*c+42*a*b*c+48*a*c^2-14*b^3-24*b^2*c+c^3

theorem split (t a b c : ℝ) (ht : t^3-24*t+14=0) :
    main t a b c * rest t (b-a*t) (c-a*(t^2-24)) = cube a b c := by
  unfold main rest cube
  linear_combination (a^3*t^3-24*a^3*t-14*a^3-24*a^2*b-3*a*b*c+b^3)*ht

theorem index (n k j : ℝ) :
    cube (8*n) (104*n-57*k+17*j) (108*k+10*j-208*n) = -7218*form n k j := by
  unfold cube form
  ring

def big (t n D E : ℝ) :=
  8*n*(3*t^2-24)+(57*D+17*E)*t+(-108*D+10*E)

def small (t D E : ℝ) :=
  (3249*t^2+6156*t-66312)*D^2 + (1938*t^2+1266*t-48672)*D*E +
    (289*t^2-170*t-6836)*E^2

theorem identity {u : Profile} {r : Root} (a : u.Exact r) (n k j : ℝ) :
    big (r.t+4) n (n*alpha r-k) (j-n*u.gamma) *
    small (r.t+4) (n*alpha r-k) (j-n*u.gamma) = -7218*form n k j := by
  have ht : (r.t+4)^3-24*(r.t+4)+14=0 := by
    have h := r.eq
    unfold poly at h
    linear_combination h
  obtain ⟨h1,h2⟩ := a.identities
  have b : 104*n-57*k+17*j-8*n*(r.t+4) = 57*(n*alpha r-k)+17*(j-n*u.gamma) := by
    linear_combination n*h1
  have c : 108*k+10*j-208*n-8*n*((r.t+4)^2-24) =
      -108*(n*alpha r-k)+10*(j-n*u.gamma) := by
    linear_combination n*h2
  rw [← index,← split (r.t+4) _ _ _ ht,b,c]
  congr 1
  · unfold big main
    linear_combination -(r.t+4)*b - c
  · unfold small rest
    ring

end
end Board.Cubic
