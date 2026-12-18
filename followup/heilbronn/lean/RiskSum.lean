import RiskDivisors
import RiskColumn

/- Partition into column layers as in plane26 colourings ArcLayers.
   For the determinant window both endpoints b=0 and b=a must be included. -/
namespace Heil.Risk
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}

lemma interior_bound {X : ℕ} (hx : X ≤ n) :
    triSum X (fun a b => (n:ℝ)/a * (a.gcd b:ℝ)) ≤ (n:ℝ)^2 * tot n := by
  rw [exchange (fun a _ => (n:ℝ)/a) hx,tot,mul_sum]
  apply sum_le_sum
  intro d hd
  have dp : 0 < d := (mem_Icc.mp hd).1
  have row : ∀ j ∈ Icc 1 (X/d),
      (∑ _k ∈ Ico 1 j, (n:ℝ)/(↑(d*j):ℝ) * d.totient) ≤ (n:ℝ)/d * d.totient := by
    intro j hj
    have jp : 0 < j := (mem_Icc.mp hj).1
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_mul]
    calc
      _ ≤ (j:ℝ) * ((n:ℝ)/(d*j:ℝ) * d.totient) := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) (by positivity)
      _ = _ := by field_simp; ring
  unfold triSum
  apply (sum_le_sum row).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have h : ((X/d:ℕ):ℝ) ≤ (n:ℝ)/d := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (Nat.div_mul_le_self X d).trans hx
  calc
    _ ≤ (n:ℝ)/d * ((n:ℝ)/d * d.totient) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by unfold weight; ring

lemma split_layers (B : ℕ) (v : Site n) :
    ((badPairs B v).card : ℝ) = ((layer B v 0 0).card : ℝ) +
        ∑ a ∈ Icc 1 v.1.val, ∑ b ∈ Icc 0 a, ((layer B v a b).card : ℝ) := by
  let h := fun p : Site n × Site n => dx v p.1
  let g := fun p : Site n × Site n => dx v p.2
  have ha : ∀ p ∈ badPairs B v, h p ∈ insert 0 (Icc 1 v.1.val) := by
    rintro ⟨i,j⟩ _
    simp only [h,dx,mem_insert,mem_Icc]
    omega
  have fit (a : ℕ) : ∀ p ∈ (badPairs B v).filter (fun p => h p = a), g p ∈ Icc 0 a := by
    rintro ⟨i,j⟩ hp
    obtain ⟨u,rfl⟩ := mem_filter.mp hp
    simp only [mem_Icc,h,g,dx]
    obtain ⟨x,y,_⟩ := bad_order u
    omega
  have eq (a : ℕ) : (∑ _p ∈ (badPairs B v).filter (fun p => h p = a), (1:ℝ)) =
      ∑ b ∈ Icc 0 a, ((layer B v a b).card : ℝ) := by
    rw [←sum_fiberwise_of_maps_to (fit a)]
    apply sum_congr rfl
    intro b _
    simp [layer,h,g]
  rw [show ((badPairs B v).card:ℝ) = ∑ _p ∈ badPairs B v, (1:ℝ) by simp,
    ←sum_fiberwise_of_maps_to ha,sum_insert (by simp),eq]
  simp only [Icc_self,sum_singleton]
  exact congrArg (_ + ·) (sum_congr rfl (fun a _ => eq a))

lemma gcd_row {a : ℕ} (ha : 0 < a) :
    (∑ b ∈ Icc 0 a, (n:ℝ)/a * (a.gcd b:ℝ)) =
       2*n + ∑ b ∈ Ico 1 a, (n:ℝ)/a * (a.gcd b:ℝ) := by
  have e : Icc 0 a = insert 0 (insert a (Ico 1 a)) := by
    ext b
    simp only [mem_Icc,mem_insert,mem_Ico]
    omega
  rw [e,sum_insert (by simp [ha.ne',Ne.symm ha.ne']),sum_insert (by simp)]
  simp only [Nat.gcd_zero_right, Nat.gcd_self]
  rw [div_mul_cancel₀ _ (by positivity)]
  ring

lemma row_bound (B : ℕ) (v : Site n) {a : ℕ} (ha : a ∈ Icc 1 v.1.val) :
    (∑ b ∈ Icc 0 a, ((layer B v a b).card : ℝ)) ≤
    (n:ℝ)*(3+6*B) + ∑ b ∈ Ico 1 a, (n:ℝ)/a * (a.gcd b:ℝ) := by
  obtain ⟨ap,ax⟩ := mem_Icc.mp ha
  have ar : (1:ℝ) ≤ a := by exact_mod_cast ap
  have an' : (a:ℝ)+1 ≤ n := by exact_mod_cast Nat.lt_of_le_of_lt ax v.1.isLt
  apply (sum_le_sum (fun b (_ : b ∈ Icc 0 a) => layer_real (b:=b) B v ap)).trans
  rw [sum_add_distrib,gcd_row ap,sum_const,nsmul_eq_mul,Nat.card_Icc,
      Nat.sub_zero,Nat.cast_add,Nat.cast_one]
  have t : ((a:ℝ)+1) * (2*(B:ℝ)*n/a) ≤ 4*B*n := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ar (show 0 ≤ (B:ℝ)*n by positivity)]
  linarith only [an',t,mul_le_mul_of_nonneg_left an' (show 0 ≤ (B:ℝ) by positivity)]

lemma total_bound (B : ℕ) (v : Site n) :
    ((badPairs B v).card : ℝ) ≤ (n:ℝ)^2 * (tot n + 4 + 6*B) := by
  rw [split_layers]
  have hv : ((layer B v 0 0).card : ℝ) ≤ (n:ℝ)^2 := by
    rw [sq]
    exact_mod_cast vertical B v
  have s := sum_le_sum (fun _ ha => row_bound B v ha)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at s
  have t := interior_bound v.1.isLt.le
  unfold triSum at t
  have w := mul_le_mul_of_nonneg_right (show (v.1.val:ℝ) ≤ n by exact_mod_cast v.1.isLt.le)
      (show 0 ≤ (n:ℝ)*(3+6*B) by positivity)
  linarith only [s,t,hv,w]

end
end Heil.Risk

