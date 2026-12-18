import Grid
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- The separation argument is adapted from plane26 colourings ArcColumn.
   Retain the signed area quotient as an extra coordinate in the injection. -/
namespace Heil.Risk
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {n B : ℕ}

def dx (v i : Site n) : ℕ := v.1.val - i.1.val

def layer (B : ℕ) (v : Site n) (a b : ℕ) :=
  ((badPairs B v).filter (fun p => dx v p.1 = a)).filter (fun p => dx v p.2 = b)

lemma layer_iff {i j v : Site n} {a b : ℕ} :
    (i,j) ∈ layer B v a b ↔ ((i,j) ∈ badPairs B v ∧ dx v i = a) ∧ dx v j = b := by
  simp [layer]

lemma bad_order {i j v : Site n} (h : (i,j) ∈ badPairs B v) :
    i.1.val ≤ j.1.val ∧ j.1.val ≤ v.1.val ∧ (area i j v).natAbs ≤ B := by
  obtain ⟨hi,hj,hb⟩ := (mem_filter.mp h).2
  change Before i j at hi
  change Before j v at hj
  unfold Before at hi hj
  exact ⟨by omega,by omega,hb⟩

lemma coords {i j v : Site n} {a b : ℕ} (h : (i,j) ∈ layer B v a b) :
    i.1.val + a = v.1.val ∧ j.1.val + b = v.1.val ∧ (area i j v).natAbs ≤ B := by
  obtain ⟨⟨hp,rfl⟩,rfl⟩ := layer_iff.mp h
  obtain ⟨x,y,z⟩ := bad_order hp
  exact ⟨by unfold dx; omega,by unfold dx; omega,z⟩

lemma expr {i j v : Site n} {a b : ℕ} (h : (i,j) ∈ layer B v a b) :
    area i j v = (a:ℤ)*(i.2.val - (j.2.val:ℤ)) +
      ((a:ℤ)-b)*((v.2.val:ℤ)-i.2.val) := by
  obtain ⟨x,y,_⟩ := coords h
  have e : (a:ℤ) = v.1.val - (i.1.val:ℤ) := by omega
  have f : (b:ℤ) = v.1.val - (j.1.val:ℤ) := by omega
  rw [e,f,area]
  ring

lemma dvd_area {i j v : Site n} {a b : ℕ} (h : (i,j) ∈ layer B v a b) :
    (a.gcd b : ℤ) ∣ area i j v := by
  have ha : (a.gcd b : ℤ) ∣ a := by exact_mod_cast Nat.gcd_dvd_left a b
  have hb : (a.gcd b : ℤ) ∣ b := by exact_mod_cast Nat.gcd_dvd_right a b
  rw [expr h]
  exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left (dvd_sub ha hb) _)

lemma same_bucket {a b r s t u : ℕ} (ap : 0 < a)
    (eq : a*u + b*r = a*s + b*t) (bucket : r/(a/a.gcd b) = t/(a/a.gcd b)) :
    t ≤ r := by
  by_contra! lt
  have h : b*(t-r) = a*u-a*s := by
    rw [Nat.mul_sub]
    omega
  have v : a ∣ b*(t-r) := by
    rw [h]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  have p := Nat.gcd_pos_of_pos_left b ap
  have sep : a/a.gcd b ≤ t-r := by
    apply Nat.le_of_dvd (Nat.sub_pos_of_lt lt)
    apply (Nat.coprime_div_gcd_div_gcd p).dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left p
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),←mul_assoc,
        Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact v
  have z := Nat.lt_mul_div_succ t (Nat.div_gcd_pos_of_pos_left b ap)
  rw [←bucket,mul_add,mul_one,mul_comm (a/a.gcd b)] at z
  have w := Nat.div_mul_le_self r (a/a.gcd b)
  omega

lemma quotient_bound {g : ℕ} (gp : 0 < g) {z : ℤ} (dv : (g:ℤ) ∣ z)
    (zh : z.natAbs ≤ B) : (z/g).natAbs ≤ B/g := by
  apply (Nat.le_div_iff_mul_le gp).mpr
  have h := congrArg Int.natAbs (Int.ediv_mul_cancel dv)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at h
  exact h.trans_le zh

theorem layer_count (B : ℕ) (v : Site n) {a b : ℕ} (ap : 0 < a) :
    (layer B v a b).card ≤ (2*(B/(a.gcd b))+1) * (n/(a/a.gcd b)+1) := by
  let g := a.gcd b
  have gp : 0 < g := Nat.gcd_pos_of_pos_left b ap
  let z := fun (p : Site n × Site n) => area p.1 p.2 v / g
  let w := fun (p : Site n × Site n) => (z p + ((B/g:ℕ):ℤ)).toNat
  let t := fun (p : Site n × Site n) => p.1.2.val/(a/g)
  have zb (i j : Site n) (h : (i,j) ∈ layer B v a b) :
      (z (i,j)).natAbs ≤ B/g := quotient_bound gp (dvd_area h) (coords h).2.2
  rw [←card_range (2*(B/(a.gcd b))+1),←card_range (n/(a/a.gcd b)+1),←card_product]
  apply card_le_card_of_injOn (fun p => (w p,t p))
  · rintro ⟨i,j⟩ h
    refine mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right i.2.isLt.le))⟩
    have m := zb i j h
    change (z (i,j) + ((B/g:ℕ):ℤ)).toNat < 2*(B/g)+1
    omega
  · rintro ⟨i,j⟩ h ⟨k,l⟩ u eq
    obtain ⟨he,ht⟩ := Prod.mk.inj eq
    have ze : z (i,j) = z (k,l) := by
      have hi := zb i j h
      have hk := zb k l u
      change (z (i,j) + ((B/g:ℕ):ℤ)).toNat = (z (k,l) + ((B/g:ℕ):ℤ)).toNat at he
      omega
    have ae : area i j v = area k l v := by
      rw [←Int.ediv_mul_cancel (dvd_area h),←Int.ediv_mul_cancel (dvd_area u)]
      exact congrArg (· * (g:ℤ)) ze
    rw [expr h, expr u] at ae
    have e : a*l.2.val + b*i.2.val = a*j.2.val + b*k.2.val := by
      zify
      linarith only [ae]
    have r := le_antisymm (same_bucket ap e.symm ht.symm) (same_bucket ap e ht)
    have s : j.2.val = l.2.val := by
      rw [r] at e
      exact (Nat.eq_of_mul_eq_mul_left ap (Nat.add_right_cancel e)).symm
    obtain ⟨x,y,_⟩ := coords h
    obtain ⟨x',y',_⟩ := coords u
    exact Prod.ext (Prod.ext (Fin.ext (Nat.add_right_cancel (x.trans x'.symm))) (Fin.ext r))
      (Prod.ext (Fin.ext (Nat.add_right_cancel (y.trans y'.symm))) (Fin.ext s))

lemma vertical (B : ℕ) (v : Site n) : (layer B v 0 0).card ≤ n*n := by
  rw [←show Fintype.card (Site n) = n*n by simp [Site],←card_univ]
  apply card_le_card_of_injOn (fun p => (p.1.2,p.2.2))
  · exact fun _ _ => mem_univ _
  · rintro ⟨i,j⟩ h ⟨k,l⟩ u eq
    obtain ⟨r,s⟩ := Prod.mk.inj eq
    obtain ⟨x,y,_⟩ := coords h
    obtain ⟨x',y',_⟩ := coords u
    exact Prod.ext (Prod.ext (Fin.ext (Nat.add_right_cancel (x.trans x'.symm))) r) (Prod.ext (Fin.ext (Nat.add_right_cancel (y.trans y'.symm))) s)

theorem layer_real (B : ℕ) (v : Site n) {a b : ℕ} (ap : 0 < a) :
    ((layer B v a b).card : ℝ) ≤
    (1 + 2*B + 2*(B:ℝ)*n/a) + (n:ℝ)/a*(a.gcd b:ℝ) := by
  have gp := Nat.gcd_pos_of_pos_left b ap
  have gr : (1:ℝ) ≤ (a.gcd b:ℝ) := by exact_mod_cast gp
  have x : ((B/(a.gcd b):ℕ):ℝ) ≤ (B:ℝ)/(a.gcd b) := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self B (a.gcd b)
  have y : ((n/(a/a.gcd b):ℕ):ℝ) ≤ (n:ℝ)*(a.gcd b:ℝ)/a := by
    apply (le_div_iff₀ (by positivity)).mpr
    have t := Nat.mul_le_mul_right (a.gcd b) (Nat.div_mul_le_self n (a/a.gcd b))
    rw [mul_assoc,Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)] at t
    exact_mod_cast t
  calc
    _ ≤ (2*((B/(a.gcd b):ℕ):ℝ)+1) * (((n/(a/a.gcd b):ℕ):ℝ)+1) := by
      exact_mod_cast layer_count (b:=b) B v ap
    _ ≤ (2*((B:ℝ)/(a.gcd b))+1) * ((n:ℝ)*(a.gcd b:ℝ)/a+1) := by
      gcongr
    _ = (1+2*((B:ℝ)/(a.gcd b))+2*(B:ℝ)*n/a) + (n:ℝ)/a*(a.gcd b:ℝ) := by
      field_simp
      ring
    _ ≤ _ := by
      have h : (B:ℝ)/(a.gcd b) ≤ B := div_le_self (by positivity) gr
      linarith only [h]
end
end Heil.Risk
