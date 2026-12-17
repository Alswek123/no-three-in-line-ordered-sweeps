import CubeHorizontal
import CubeSides

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

variable {m : ℕ} {c s δ : F}

theorem d_zero (A : Block S c 0) (s : F) :
    A.dblZ s = A.H-A.a*A.b*s-A.a*s^2 := by
  simp [Block.dblZ,Block.doubleZ,Block.offset]

theorem same_coeff (f : F → F) (h : ∀ t, f t ≠ 0) (g : ∑ t, f t = 0) :
    ∀ t, f t = f 0 := by
  have a : ∀ x y z : F, x ≠ 0 → y ≠ 0 → z ≠ 0 → x+y+z=0 → y=x ∧ z=x := by decide
  rw [fsum] at g
  obtain ⟨u,v⟩ := a _ _ _ (h _) (h _) (h _) g
  intro t
  rcases tri t with rfl|rfl|rfl <;> first | rfl | assumption

def missP (P : Side S 1) (c s : F) : F := K c s + P.x (c+s) - s*P.v (c+s)
def missM (M : Side S (-1)) (c s : F) : F := Jm c s + M.x (c-s) - s*M.v (c-s)

theorem left_p (h : Shape S 2) (A : Block S c 0) (P : Side S 1) (k : PairAt A s t) :
    A.dblZ s+t = missP P c s := by
  simpa [missP,K] using P.miss_at h A k
theorem left_m (h : Shape S 2) (A : Block S c 0) (M : Side S (-1)) (k : PairAt A s t) :
    A.dblZ s-t = missM M c s := by
  simpa [missM,Jm,sub_eq_add_neg] using M.miss_at h A k

theorem one_front (h : Shape S 2) (A : RowData S 0) (P : Side S 1) (M : Side S (-1))
    (c s : F) : (A c).dblZ s + missP P c s + missM M c s = 0 := by
  obtain ⟨t,k⟩ := (A c).pair_at s
  rw [← left_p h (A c) P k,← left_m h (A c) M k]
  fring

theorem one_coeff (h : Shape S 2) (A : RowData S 0) (P : Side S 1) (M : Side S (-1)) :
    (∀ c, (A c).a = (A 0).a) ∧ (∑ c, (A c).a*(A c).b) + (∑ c, P.v c) + (∑ c, M.v c) = 0 := by
  have g (s : F) : (∑ c, (A c).H) + (∑ c, P.x c) + (∑ c, M.x c) +
      (-((∑ c, (A c).a*(A c).b)+(∑ c, P.v c)+(∑ c, M.v c)))*s +
      (-(∑ c, (A c).a))*s^2 = 0 := by
    have l := sum_congr (rfl : (univ:Finset F)=univ) (fun c _ => one_front h A P M c s)
    simp only [d_zero,missP,missM,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul,
      kc,jc,movePlus,moveMinus,sumField] at l
    linear_combination l
  obtain ⟨_,b,k⟩ := coef _ _ _ g
  exact ⟨same_coeff _ (fun c => (A c).nz) (neg_eq_zero.mp k),neg_eq_zero.mp b⟩

theorem one_sum (h : Shape S 2) (A : RowData S 0) (P : Side S 1) (M : Side S (-1))
    (ha : ∀ c, (A c).a = (A 0).a) :
    (∑ c, P.v c) + (∑ c, M.v c) = 0 := by
  have g (c : F) :
      (A 0).a + (∑ c, P.x c) + (∑ c, M.x c) - (∑ c, c*P.v c) + (∑ c, c*M.v c) +
      (-2+(∑ c, P.v c)-(∑ c, M.v c))*c = 0 := by
    have l := sum_congr (rfl : (univ:Finset F)=univ) (fun s _ => one_front h A P M c s)
    simp only [d_zero,missP,missM,sum_add_distrib,sum_sub_distrib,← mul_sum,ks,js,plusSum,minusSum,
      addMoment,subMoment,sumField,sumF,sumF2] at l
    rw [ha c,← mul_sum,sumF,mul_zero] at l
    linear_combination l
  have i := g 0
  have j := g 1
  have t : -2+(∑ c, P.v c)-(∑ c, M.v c) = 0 := by linear_combination j-i
  have k : ∀ x y : F, x ≠ 0 → y ≠ 0 → -2+x-y=0 → x+y=0 := by decide
  exact k _ _ (P.sum_ne h) (M.sum_ne h) t

theorem one_back (h : Shape S 2) (A : RowData S 0) (P : Side S 1)
    (ha : ∀ c, (A c).a = (A 0).a)
    (hb : ∑ c, (A c).b = 0) : (∑ c, (A c).g) = 0 := by
  have step (c : F) : ∑ s, (missP P c s - (A c).dblZ s) = (A c).b + (A c).a*(A c).g := by
    apply (A c).step_sum
    intro s
    obtain ⟨t,e⟩ := (A c).pair_at s
    simpa only [← left_p h (A c) P e,add_sub_cancel_left] using e
  have g := sum_congr (rfl : (univ:Finset F)=univ) (fun c _ => step c)
  rw [sum_comm] at g
  have eq (s : F) : ∑ c, (missP P c s - (A c).dblZ s) =
      -s + (∑ c, P.x c) - s*(∑ c, P.v c) - ∑ c, (A c).H := by
    simp only [missP,d_zero,ha,sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,kc,movePlus,sumField,hb]
    ring
  simp_rw [eq,ha] at g
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,sum_neg_distrib,sumField,sumF,hb,
    neg_zero,zero_mul,zero_add,sub_zero] at g
  exact (mul_eq_zero.mp g.symm).resolve_left (A 0).nz

theorem no_one (h : Shape S 2) : False := by
  let A : RowData S 0 := fun c => Classical.choice (block_exists h h.zero c)
  obtain ⟨P⟩ := side_exists h (show (1:F) ≠ 0 by decide)
  obtain ⟨M⟩ := side_exists h (show (-1:F) ≠ 0 by decide)
  obtain ⟨ha,k⟩ := one_coeff h A P M
  have l := one_sum h A P M ha
  simp_rw [ha,← mul_sum,add_assoc,l,add_zero] at k
  have b := (mul_eq_zero.mp k).resolve_left (A 0).nz
  exact horizontal_bad h.cap A _ ha (one_back h A P ha b)

end Cube27
