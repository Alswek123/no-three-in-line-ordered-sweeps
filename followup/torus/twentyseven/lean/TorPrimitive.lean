import TorBasic
import Mathlib.Data.Int.GCD
/-!
Compare the cyclic formulation with the projection of a primitive
integer line with arbitrary integer base point and parameter.
-/
namespace TorusSix

def Projected (M N : ℤ) (w : Pt) (a b : ℤ) (p : Pt) : Prop :=
  ∃ t : ℤ, w.1+t*a ≡ p.1 [ZMOD M] ∧ w.2+t*b ≡ p.2 [ZMOD N]

def Collinear (M N : ℤ) (p q r : Pt) : Prop :=
  ∃ (w : Pt) (a b : ℤ), Int.gcd a b = 1 ∧
    Projected M N w a b p ∧ Projected M N w a b q ∧ Projected M N w a b r

def NoThree (M N : ℤ) (S : Board) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear M N p q r

variable {M N : ℤ} {p q r w : Pt} {a b : ℤ}

lemma factor_step (a b : ℤ) :
    ∃ u v d : ℤ, Int.gcd u v = 1 ∧ a = u*d ∧ b = v*d := by
  by_cases h : 0 < Int.gcd a b
  · obtain ⟨d,u,v,_,e,s,t⟩ := Int.exists_gcd_one' h
    exact ⟨u,v,d,e,s,t⟩
  · have hz : Int.gcd a b = 0 := by omega
    have ha : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left
    have hb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right
    simp [hz] at ha hb
    exact ⟨1,0,0,by decide,by simp [ha],by simp [hb]⟩

lemma project_step {u v d : ℤ} (ea : a = u*d) (eb : b = v*d)
    (h : On M N p a b q) : Projected M N p u v q := by
  obtain ⟨t,hx,hy⟩ := h
  refine ⟨d*t,?_,?_⟩
  · convert (Int.ModEq.refl p.1).add hx using 1 <;> try rw [ea]
    all_goals ring
  · convert (Int.ModEq.refl p.2).add hy using 1 <;> try rw [eb]
    all_goals ring

lemma Projected.difference (h : Projected M N w a b p)
    (k : Projected M N w a b q) : On M N p a b q := by
  obtain ⟨t,hx,hy⟩ := h
  obtain ⟨s,kx,ky⟩ := k
  refine ⟨s-t,?_,?_⟩
  · convert kx.sub hx using 1
    ring
  · convert ky.sub hy using 1
    ring

theorem line_iff : Line M N p q r ↔ Collinear M N p q r := by
  constructor
  · rintro ⟨a,b,h,k⟩
    obtain ⟨u,v,d,hg,ea,eb⟩ := factor_step a b
    exact ⟨p,u,v,hg,⟨0,by simp [Int.ModEq]⟩,project_step ea eb h,project_step ea eb k⟩
  · rintro ⟨w,a,b,_,h,k,l⟩
    exact ⟨a,b,h.difference k,h.difference l⟩

theorem cap_iff {S : Board} : Cap M N S ↔ NoThree M N S := by
  simp only [Cap,NoThree,line_iff]

end TorusSix
