import Defect

/-! Squared-distance estimate in the transition region. -/
namespace Board.Profile
noncomputable section
variable (u : Profile)

def Room (s v t : ℝ) : Prop := v^2 ≤ s^2 ∧ v^2+t^2 ≤ s^2+u.sep^2

theorem room_eq {s v s' v' t : ℝ} (hs : s^2=s'^2) (hv : v^2=v'^2) (q : u.Room s' v' t) :
    u.Room s v t := by
  unfold Room at *
  rwa [hs,hv]

theorem both_out {t v : ℝ} (p : 0 ≤ v) (a : v ≤ t) (b : v ≤ u.sep+2*u.h) :
    u.Room (t+2*u.h) v t := by
  have h := u.bh.1
  have s := pow_le_pow_left₀ p (show v ≤ t+2*u.h by linarith) 2
  refine ⟨s,?_⟩
  rcases le_total t u.sep with c|c
  · exact add_le_add s (pow_le_pow_left₀ (p.trans a) c 2)
  have l := mul_nonneg (sub_nonneg.mpr c) (show 0 ≤ u.h by linarith)
  linarith only [l,pow_le_pow_left₀ p b 2]

theorem one_out {s t : ℝ} (p : 0 ≤ t) (a : t ≤ s) (b : 2*t-u.sep ≤ s) :
    u.Room s t t := by
  have f := pow_le_pow_left₀ p a 2
  refine ⟨f,?_⟩
  rcases le_total t u.sep with h|h
  · exact add_le_add f (pow_le_pow_left₀ p h 2)
  have g := pow_le_pow_left₀ (show 0 ≤ 2*t-u.sep by linarith) b 2
  linarith only [g,sq_nonneg (t-u.sep)]

theorem room {x z : ℝ} (xz : x ≤ z) (g : u.g ≤ 1+x-z) :
    u.Room (x+z-1-u.p) (u.distP x-u.distP z) (u.distP x+u.distP z) := by
  have k : z-x ≤ u.sep+2*u.h := by unfold sep; linarith
  have w : u.c+u.d=1+u.p := by unfold c d; ring
  have b : u.d-u.c=2*u.h := by unfold c d; ring
  have t : x+z-1-u.p=x-u.c+(z-u.d) := by linarith only [w]
  rw [t]
  rcases le_total x u.c with a|a
  · rw [u.dist_before a]
    rcases le_total z u.c with q|q
    · rw [u.dist_before q]
      apply u.room_eq _ _ (u.both_out (sub_nonneg.mpr xz) (by linarith only [q]) k)
      · rw [show x-u.c+(z-u.d)= -(u.c-x+(u.c-z)+2*u.h) by linarith only [b]]
        exact neg_sq _
      ring
    rcases le_total z u.d with h|h
    · rw [u.dist_within q h,sub_zero,add_zero]
      exact u.room_eq (neg_sq _).symm rfl (u.one_out (sub_nonneg.mpr a)
        (by linarith only [h]) (by linarith only [b,k]))
    rw [u.dist_after h]
    have e : (u.c-x-(z-u.d))^2=(x-u.c+(z-u.d))^2 := by ring
    have f := add_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr h)
    exact ⟨e.le,add_le_add e.le (pow_le_pow_left₀ f (by linarith only [k,b]) 2)⟩
  rcases le_total u.d x with h|h
  · rw [u.dist_after h,u.dist_after (h.trans xz)]
    apply u.room_eq _ _ (u.both_out (sub_nonneg.mpr xz) (by linarith only [h]) k)
    · rw [show x-u.c+(z-u.d) = x-u.d+(z-u.d)+2*u.h by linarith only [b]]
    ring
  rw [u.dist_within a h]
  rcases le_total z u.d with l|l
  · rw [u.dist_within (a.trans xz) l]
    unfold Room
    simp only [sub_zero,add_zero]
    constructor <;> linarith only [sq_nonneg (x-u.c+(z-u.d)),sq_nonneg u.sep]
  rw [u.dist_after l,zero_sub,zero_add]
  exact u.room_eq rfl (neg_sq _) (u.one_out (sub_nonneg.mpr l)
    (by linarith only [a]) (by linarith only [b,k]))

end
end Board.Profile
