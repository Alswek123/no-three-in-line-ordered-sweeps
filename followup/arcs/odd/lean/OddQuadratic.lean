import OddMinimal

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

def DX (z : K × K) : Bi K := C (X-C z.1)
def DY (z : K × K) : Bi K := X-C (C z.2)
def cc (a : K) : Bi K := C (C a)

@[simp] theorem dxdeg (z : K × K) : td (DX z) = 1 := by rw [DX,td_C,natDegree_X_sub_C]
@[simp] theorem ccdeg (a : K) : td (cc a) = 0 := by simp [cc]

@[simp] theorem dydeg (z : K × K) : td (DY z) = 1 := by
  apply le_antisymm
  · exact (td_sub_le _ _).trans (by simp)
  · by_contra! h
    have w := td_le.mp (show td (DY z) ≤ 0 by omega) 1 0 (by decide)
    simp [DY] at w

theorem decomp_y {p : Bi K} {d : ℕ} (h : td p ≤ d+1) (z : K × K) :
    ∃ v : Bi K,td v ≤ d ∧ p = C (p.eval (C z.2)) + DY z * v := by
  obtain ⟨v,hv⟩ := X_sub_C_dvd_sub_C_eval (p:=p) (a:=C z.2)
  change p - C (p.eval (C z.2)) = DY z * v at hv
  refine ⟨v,?_,by rw [← hv];abel⟩
  by_cases hn : v=0
  · simp [hn]
  have hu : td (C (p.eval (C z.2))) ≤ d+1 := by
    rw [td_C]
    exact (td_eval (by simp)).trans h
  have ht := (td_sub_le _ _).trans (max_le h hu)
  rw [hv,td_mul (show DY z ≠ 0 from X_sub_C_ne_zero _) hn,dydeg] at ht
  omega

theorem line_power {v : K[X]} {d : ℕ} {x : K} (h : v.natDegree ≤ d)
    (dv : (X-C x)^d ∣ v) : ∃ a : K, v = C a * (X-C x)^d := by
  obtain ⟨p,hp⟩ := dv
  by_cases hn : p = 0
  · exact ⟨0,by simp [hp,hn]⟩
  rw [hp,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero x)) hn,natDegree_pow,
    natDegree_X_sub_C,mul_one] at h
  exact ⟨p.coeff 0,by rw [hp,← eq_C_of_natDegree_eq_zero (p:=p) (by omega),mul_comm]⟩

def Twice (p : Bi K) (z : K × K) : Prop :=
  ∀ b : K[X], b.eval z.1 = z.2 → (X-C z.1)^2 ∣ p.eval b

def form (z : K × K) (a b c : K) :=
  cc a * (DX z)^2 + cc b * DX z * DY z + cc c * (DY z)^2

theorem at_double {p : Bi K} {z : K × K} (d : td p ≤ 2) (hh : Twice p z) :
    ∃ a b c : K, p = form z a b c := by
  obtain ⟨v,hv,pv⟩ := decomp_y (d:=1) d z
  obtain ⟨w,hw,vw⟩ := decomp_y (d:=0) hv z
  obtain ⟨a,ha⟩ := line_power ((td_eval (by simp : (C z.2).natDegree ≤ 1)).trans d)
    (hh _ eval_C)
  let r : K[X] := C z.2 + (X-C z.1)
  have he : r.eval z.1 = z.2 := by simp [r]
  have hd : (X-C z.1)^2 ∣ (p.eval r - p.eval (C z.2)) :=
    dvd_sub (hh r he) (hh _ eval_C)
  have ee : p.eval r - p.eval (C z.2) = (X-C z.1) * v.eval r := by
    have h := congrArg (eval r) pv
    simp only [DY,eval_add,eval_sub,eval_mul,eval_C,eval_X] at h
    rw [h]
    unfold r
    ring
  rw [ee,pow_two,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
  have hz : X-C z.1 ∣ v.eval (C z.2) := by
    have e := congrArg (eval r) vw
    simp only [DY,eval_add,eval_sub,eval_mul,eval_C,eval_X] at e
    rw [e,add_sub_cancel_left] at hd
    simpa using dvd_sub hd (dvd_mul_right (X-C z.1) (w.eval r))
  obtain ⟨b,hb⟩ := line_power ((td_eval (by simp : (C z.2).natDegree ≤ 1)).trans hv)
    (by simpa using hz)
  let c := (w.coeff 0).coeff 0
  have hw' : w = cc c := const_td (by omega)
  refine ⟨a,b,c,?_⟩
  conv_lhs => rw [pv,ha,vw,hb,hw']
  simp only [form,cc,DX,DY,map_mul,map_pow]
  ring

theorem deriv_double {p : K[X]} {a : K} (hh : (X-C a)^2 ∣ p) :
    (derivative p).eval a = 0 := by
  obtain ⟨v,hv⟩ := hh
  rw [hv,derivative_mul,derivative_pow]
  simp

theorem double_shift {z w : K × K} {a b c : K}
    (h : Twice (form z a b c) w) (r : K) :
    2*a*(w.1-z.1)+b*(w.2-z.2) + r*(b*(w.1-z.1)+2*c*(w.2-z.2)) = 0 := by
  let l := C w.2 + C r * (X-C w.1)
  have d := deriv_double (h l (by simp [l]))
  simp only [form,DX,DY,cc,eval_add,eval_mul,eval_C,eval_sub,eval_X,eval_pow,l] at d
  simp [derivative_mul,derivative_pow] at d
  linear_combination d

theorem disc_zero {z w : K × K} {a b c : K}
    (h : Twice (form z a b c) w) (ne : w ≠ z) : 4*a*c - b^2 = 0 := by
  have s := double_shift h 0
  have t := double_shift h 1
  by_cases hx : w.1 = z.1
  · have hy : w.2-z.2 ≠ 0 := sub_ne_zero.mpr (fun hy => ne (Prod.ext hx hy))
    apply mul_right_cancel₀ hy
    rw [zero_mul]
    linear_combination 2*a*(t-s)-b*s
  · apply mul_right_cancel₀ (sub_ne_zero.mpr hx)
    rw [zero_mul]
    linear_combination 2*c*s-b*(t-s)

theorem scaled_square {p : Bi K} {z w : K × K} (ht : (2:K) ≠ 0)
    (d : td p ≤ 2) (n : p ≠ 0) (h : Twice p z) (h' : Twice p w) (ne : w ≠ z) :
    ∃ l : K, l ≠ 0 ∧ ∃ v : Bi K, td v ≤ 1 ∧ cc l * p = v^2 := by
  obtain ⟨a,b,c,hf⟩ := at_double d h
  rw [hf] at h' n ⊢
  have e := disc_zero h' ne
  by_cases ha : a = 0
  · have hb : b = 0 := by simpa [ha] using e
    have hc : c ≠ 0 := by
      rintro rfl
      simp [form,cc,ha,hb] at n
    refine ⟨c,hc,cc c * DY z,(td_mul_le _ _).trans (by simp),?_⟩
    simp [form,ha,hb,cc,mul_pow]
    ring
  have h4 : (4:K) ≠ 0 := by
    rw [show (4:K) = 2*2 by norm_num]
    exact mul_ne_zero ht ht
  refine ⟨4*a,mul_ne_zero h4 ha, cc (2*a)*DX z + cc b*DY z,?_,?_⟩
  · apply (td_add_le _ _).trans
    exact max_le ((td_mul_le _ _).trans (by simp)) ((td_mul_le _ _).trans (by simp))
  have hd := congrArg (@cc K _) e
  simp only [form,cc,map_mul,map_pow,map_sub,map_zero,map_ofNat] at hd ⊢
  linear_combination (DY z)^2 * hd

end OddSecants
