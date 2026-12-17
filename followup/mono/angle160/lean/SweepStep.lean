import SweepHinge

noncomputable section
open Finset
open scoped Classical Real
namespace MonoSweep
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

/-- (r,s) in the strict first octant is a same-colour displacement. -/
def forward (r s : ℤ) : Prop := 0 < s ∧ s < r ∧ (2:ℤ) ∣ r + s

lemma coordinates {r s : ℤ} (h : forward r s) :
    ∃ x y : ℤ, 0 < y ∧ y < x ∧ r = x+y ∧ s = x-y := by
  obtain ⟨hs,hr,u,hu⟩ := h
  exact ⟨u,r-u,by omega,by omega,by ring,by omega⟩

lemma standard {x y : ℤ} (hy : 0 < y) (hx : y < x) : forward (x+y) (x-y) :=
  ⟨by omega, by omega, ⟨x,by ring⟩⟩

theorem same_ray {u v r s : ℤ} (h : IsCoprime u v)
    (eq : (u+v)*s = (u-v)*r) (even : (2:ℤ) ∣ r+s) :
    ∃ k : ℤ, r = k*(u+v) ∧ s = k*(u-v) := by
  obtain ⟨x,hx⟩ := even
  let y := r-x
  have ex : r = x+y := by unfold y;ring
  have ey : s = x-y := by unfold y;omega
  have e : u*y = v*x := by
    rw [ex,ey] at eq
    linarith
  obtain ⟨a,b,ab⟩ := h
  let k := a*x+b*y
  have p : k*u = x := by
    unfold k
    linear_combination x*ab + b*e
  have q : k*v = y := by
    unfold k
    linear_combination y*ab - a*e
  exact ⟨k,by rw [mul_add,p,q,ex],by rw [mul_sub,p,q,ey]⟩

theorem step_exists {r s : ℤ} (h : forward r s) :
    ∃ u v k : ℕ, 0 < v ∧ v < u ∧ u.Coprime v ∧ 0 < k ∧
      r = k*((u:ℤ)+v) ∧ s = k*((u:ℤ)-v) := by
  obtain ⟨x,y,hy,hx,ex,ey⟩ := coordinates h
  let m := x.toNat
  let n := y.toNat
  have m0 : 0 < m := by unfold m; omega
  have n0 : 0 < n := by unfold n; omega
  have nm : n < m := by unfold m n; omega
  have g := Nat.gcd_pos_of_pos_left n m0
  have M : m.gcd n * (m / m.gcd n) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have N : m.gcd n * (n / m.gcd n) = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have V : 0 < n / m.gcd n := by
    by_contra! b
    rw [Nat.eq_zero_of_le_zero b,mul_zero] at N
    omega
  refine ⟨_,_,_,V,Nat.div_lt_div_of_lt_of_dvd (Nat.gcd_dvd_left m n) nm,
    Nat.coprime_div_gcd_div_gcd g,g,?_,?_⟩
  · rw [mul_add,← Nat.cast_mul,← Nat.cast_mul,M,N]
    unfold m n
    omega
  rw [mul_sub,← Nat.cast_mul,← Nat.cast_mul,M,N]
  unfold m n
  omega

theorem step_unique {u v u' v' : ℤ} (hu : 0 < u) (hv : 0 < v) (hu' : 0 < u')
    (hv' : 0 < v') (h : IsCoprime u v) (k : IsCoprime u' v')
    (e : (u+v)*(u'-v') = (u-v)*(u'+v')) : u = u' ∧ v = v' := by
  obtain ⟨a,aa,ab⟩ := same_ray h e ⟨u',by ring⟩
  have f : (u'+v')*(u-v) = (u'-v')*(u+v) := by linarith
  obtain ⟨b,ba,_⟩ := same_ray k f ⟨u,by ring⟩
  have ap : 0 < a := by
    by_contra! q
    linarith [mul_nonpos_of_nonpos_of_nonneg q (add_pos hu hv).le]
  have bp : 0 < b := by
    by_contra! q
    linarith [mul_nonpos_of_nonpos_of_nonneg q (add_pos hu' hv').le]
  have e1 := mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (add_pos hu hv).le
  have e2 := mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) (add_pos hu' hv').le
  have a1 : a = 1 := by
    by_contra ne
    linarith [mul_pos (show 0 < a-1 by omega) (add_pos hu hv)]
  rw [a1,one_mul] at aa ab
  constructor <;> omega

end MonoSweep
