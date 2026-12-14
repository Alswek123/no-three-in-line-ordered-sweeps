import Field
/-! A finite signed lattice certificate. Only integer comparisons enter the checks. -/
namespace Board.Short

def M : ℤ := 1000000000000000000000000
def A : ℤ := 1576823396873808450546493
def G : ℤ := 1322804259402982144544651
theorem mp : 0 < M := by decide

def marked (n k : ℤ) : Prop :=
  n=1 ∨ (n=2 ∧ k=4) ∨
  (n=3 ∧ k=5) ∨
  (n=5 ∧ k=8) ∨
  (n=12 ∧ k=19) ∨
  (n=19 ∧ k=30) ∨
  (n=26 ∧ k=41) ∨
  (n=52 ∧ k=82) ∨
  (n=78 ∧ k=123) ∨
  (n=104 ∧ k=164) ∨
  (n=130 ∧ k=205) ∨
  (n=397 ∧ k=626) ∨
  (n=423 ∧ k=667) ∨
  (n=1165 ∧ k=1837) ∨
  (n=1933 ∧ k=3048) ∨
  (n=2701 ∧ k=4259)
instance (n k : ℤ) : Decidable (marked n k) := by unfold marked; infer_instance

def dist (n : ℤ) : ℤ := min ((G*n)%M) (M-(G*n)%M)

theorem near (n j : ℤ) : dist n ≤ |G*n-M*j| := by
  unfold dist
  have d := Int.emod_add_ediv (G*n) M
  rcases le_or_gt j (G*n/M) with h|h
  · refine le_trans (min_le_left _ _) (le_trans ?_ (le_abs_self _))
    linarith only [d,mul_le_mul_of_nonneg_left h mp.le]
  refine le_trans (min_le_right _ _) (le_trans ?_ (neg_le_abs _))
  linarith only [d,mul_le_mul_of_nonneg_left (show G*n/M+1 ≤ j by omega) mp.le]

structure Band where
  lo : ℤ
  hi : ℤ
  t : ℤ
  x : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  R : ℕ
  S : ℕ

namespace Band
variable (v : Band)

def hit (n k : ℤ) : Prop :=
  v.lo ≤ n ∧ n ≤ v.hi ∧
  -17*M ≤ 10*n*(A*n-M*k+n) ∧ 3000*n*(A*n-M*k-n) ≤ M*v.t ∧
  10*n*(dist n-n) ≤ (v.t+6000)*M
instance (n k : ℤ) : Decidable (v.hit n k) := by unfold hit; infer_instance

def window : Prop :=
  0 < v.lo ∧ 0 ≤ v.t ∧ v.hi ≤ v.t^2 ∧ v.hi ≤ v.x ∧
  17*M ≤ 10*v.lo*(v.x-v.hi) ∧ M*v.t ≤ 3000*v.lo*(v.x-v.hi) ∧
  v.a*v.d-v.c*v.b=1 ∧
  |v.a*M-v.b*A| *v.hi+|v.b| *v.x < M*(v.R+1) ∧
  |v.c*M-v.d*A| *v.hi+|v.d| *v.x < M*(v.S+1)
instance : Decidable v.window := by unfold window; infer_instance

def checked : Prop :=
  ∀ i : Fin (2*v.R+1), ∀ j : Fin (2*v.S+1),
  let r : ℤ := i.val-(v.R:ℤ)
  let s : ℤ := j.val-(v.S:ℤ)
  let n := v.d*r+v.b*s
  let k := v.c*r+v.a*s
  v.hit n k → marked n k
instance : Decidable v.checked := by unfold checked; infer_instance

theorem control {n k : ℤ} (h : v.window) (e : v.hit n k) :
    |A*n-M*k| ≤ v.x := by
  obtain ⟨p,_,_,hx,l,r,_⟩ := h
  obtain ⟨lo,hi,left,right,_⟩ := e
  have t := mul_le_mul_of_nonneg_right lo (sub_nonneg.mpr hx)
  have u := mul_le_mul_of_nonneg_left hi (p.le.trans lo)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ (p.trans_le lo)
    linarith only [t,u,l,left]
  · apply le_of_mul_le_mul_left _ (p.trans_le lo)
    linarith only [t,u,r,right]

theorem coordinate {n k a b : ℤ} {R : ℕ} (h : v.window) (e : v.hit n k)
    (c : |a*M-b*A| *v.hi+|b| *v.x < M*(R+1)) : |a*n-b*k| ≤ (R:ℤ) := by
  have y : |n| ≤ v.hi := by rw [abs_of_nonneg (h.1.le.trans e.1)]; exact e.2.1
  have z : M*|a*n-b*k| < M*(R+1) := by
    apply lt_of_le_of_lt _ c
    rw [show M*|a*n-b*k|=|M*(a*n-b*k)| by rw [abs_mul,abs_of_pos mp]]
    rw [show M*(a*n-b*k)=(a*M-b*A)*n+b*(A*n-M*k) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left y (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (v.control h e) (abs_nonneg _))
  have := lt_of_mul_lt_mul_left z mp.le
  omega

theorem index {n : ℤ} {R : ℕ} (h : |n| ≤ (R:ℤ)) :
    ∃ i : Fin (2*R+1), (i.val:ℤ)-(R:ℤ)=n := by
  rw [abs_le] at h
  exact ⟨⟨(n+R).toNat,by omega⟩,by dsimp; omega⟩

theorem sound {n k : ℤ} (h : v.window) (z : v.checked) (e : v.hit n k) : marked n k := by
  have h0 := h
  obtain ⟨_,_,_,_,_,_,det,r,s⟩ := h
  obtain ⟨i,hi⟩ := index (v.coordinate (n:=n) (k:=k) h0 e r)
  obtain ⟨j,hj⟩ := index (v.coordinate (n:=n) (k:=k) h0 e s)
  let J : Fin (2*v.S+1) := ⟨2*v.S-j.val,by omega⟩
  have jval : (J.val:ℤ)-v.S = -(v.c*n-v.d*k) := by
    dsimp only [J]
    omega
  have b := z i J
  dsimp only at b
  rw [hi,jval] at b
  rw [show v.d*(v.a*n-v.b*k)+v.b* -(v.c*n-v.d*k)=n by linear_combination n*det,
      show v.c*(v.a*n-v.b*k)+v.a* -(v.c*n-v.d*k)=k by linear_combination k*det] at b
  exact b e

end Band
end Board.Short
