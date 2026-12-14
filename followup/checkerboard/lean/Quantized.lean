import Bands
import Denominator

namespace Board.Short
noncomputable section
variable {u : Profile} {r : Root}

theorem fine (r : Root) :
    0.57609234850545184701362045315 ≤ r.t ∧ r.t ≤ 0.57609234850545184701362045316 := by
  have z := r.eq
  have lo : 0 ≤ r.t := by linarith [show 4.576 ≤ r.t+4 from (Cubic.t_window r).1]
  have monotone (x y : ℝ) (p : 0 ≤ x) (q : x ≤ y) : poly x ≤ poly y := by
    unfold poly
    linarith only [q,pow_le_pow_left₀ p q 2,pow_le_pow_left₀ p q 3]
  constructor
  · by_contra! h
    have t := monotone _ _ lo h.le
    rw [z] at t
    norm_num [poly] at t
  · by_contra! h
    have t := monotone _ _ (by norm_num) h.le
    rw [z] at t
    norm_num [poly] at t

theorem rounded (a : u.Exact r) :
    |(A:ℝ)-M*alpha r| ≤ 1 ∧ |(G:ℝ)-M*u.gamma| ≤ 1 := by
  obtain ⟨lo,hi⟩ := fine r
  have low := pow_le_pow_left₀ (by norm_num) lo 2
  have high := pow_le_pow_left₀ (by linarith : 0 ≤ r.t) hi 2
  unfold alpha Profile.gamma
  rw [a.parameter,a.hp,a.hh]
  norm_num [M,A,G,abs_le]
  refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith only [lo,hi,low,high]

theorem real_test (a : u.Exact r) {n k j : ℕ} (hn : 1 ≤ n)
    (dl : (-1.7)*(1/(n:ℝ)) ≤ n*alpha r-k)
    (dh : n*alpha r-k ≤ 1/(3000*Real.sqrt n))
    (err : |(j:ℝ)-n*u.gamma| ≤ 300*(n*alpha r-k+2*(1/(n:ℝ))))
    (v : Band) (h : v.window) (lo : v.lo ≤ n) (hi : (n:ℤ) ≤ v.hi) : v.hit n k := by
  have np : 0 < (n:ℝ) := by positivity
  have p : (0:ℝ) < M := by exact_mod_cast mp
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have rt : Real.sqrt n ≤ (v.t:ℝ) := by
    apply le_of_sq_le_sq _ (by exact_mod_cast h.2.1)
    rw [sq]
    exact_mod_cast hi.trans h.2.2.1
  have da : -1.7 ≤ n*(n*alpha r-k) := by
    have l := mul_le_mul_of_nonneg_left dl np.le
    rw [show (n:ℝ)*((-1.7)*(1/n))= -1.7 by field_simp; ring] at l
    exact l
  have db : 3000*n*(n*alpha r-k) ≤ (v.t:ℝ) := by
    have b := mul_le_mul_of_nonneg_left dh (by positivity : 0 ≤ 3000*(n:ℝ))
    rw [show 3000*(n:ℝ)*(1/(3000*Real.sqrt n))=Real.sqrt n by
      have s : 0 < Real.sqrt n := by positivity
      field_simp
      linarith only [sq]] at b
    exact b.trans rt
  obtain ⟨ra,rg⟩ := rounded a
  obtain ⟨na,nb⟩ := abs_le.mp ra
  have low := mul_le_mul_of_nonneg_left na np.le
  have high := mul_le_mul_of_nonneg_left nb np.le
  have ma : -17*(M:ℝ) ≤ 10*n*(A*(n:ℝ)-M*k+n) := by
    linarith only [mul_le_mul_of_nonneg_left low np.le,mul_le_mul_of_nonneg_left da p.le]
  have mb : 3000*n*(A*(n:ℝ)-M*k-n) ≤ (M:ℝ)*v.t := by
    linarith only [mul_le_mul_of_nonneg_left high np.le,mul_le_mul_of_nonneg_left db p.le]
  have z : (dist n:ℝ) ≤ |(G:ℝ)*n-M*j| := by exact_mod_cast near n j
  have w : (dist n:ℝ) ≤ n+(M:ℝ)*(300*(n*alpha r-k+2*(1/(n:ℝ)))) := by
    refine z.trans ?_
    rw [show (G:ℝ)*n-M*j=(G-M*u.gamma)*n - M*(j-n*u.gamma) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos np,abs_of_pos p]
    apply add_le_add _ (mul_le_mul_of_nonneg_left err p.le)
    simpa using mul_le_mul_of_nonneg_right rg np.le
  have mc : 10*n*((dist n:ℝ)-n) ≤ ((v.t:ℝ)+6000)*M := by
    have i : (n:ℝ)*(1/n) = 1 := by field_simp
    linarith only [mul_le_mul_of_nonneg_left w np.le,mul_le_mul_of_nonneg_left db p.le,
      congrArg (fun x : ℝ => (M:ℝ)*x) i]
  exact ⟨lo,hi,by exact_mod_cast ma,by exact_mod_cast mb,by exact_mod_cast mc⟩

end
end Board.Short
