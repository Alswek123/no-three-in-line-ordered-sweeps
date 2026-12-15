import LargeLift

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

def lineAt (w : K × K) : K[X] := C w.1*X+C w.2

theorem lineAt_small (w : K × K) : (lineAt w).natDegree ≤ 1 := by
  rw [lineAt,natDegree_add_C]
  simpa using natDegree_C_mul_X_pow_le w.1 1

@[simp] theorem lineAt_eval (w : K × K) (x : K) :
    (lineAt w).eval x = w.1*x+w.2 := by simp [lineAt]

@[simp] theorem lineAt_deriv (w : K × K) : derivative (lineAt w) = C w.1 := by
  simp [lineAt,derivative_mul]

structure Touch (p : Bi K) (w : K × K) (x : K) : Prop where
  two : (X-C x)^2 ∣ p.eval (lineAt w)
  exact_two : ¬(X-C x)^3 ∣ p.eval (lineAt w)
  good : ((partY p).eval (lineAt w)).eval x ≠ 0

variable {p B : Bi K} {w : K × K} {x : K}

theorem Touch.ne (ht : Touch p w x) : p.eval (lineAt w) ≠ 0 :=
  fun h => ht.exact_two (h ▸ dvd_zero _)

theorem Touch.component (ht : Touch p w x) :
    ∃ r v : Bi K, Prime r ∧ p = r*v ∧ 1 < td r ∧ (v.eval (lineAt w)).eval x ≠ 0 ∧
      ¬r ∣ partY p := by
  let z := (x,(lineAt w).eval x)
  have hv : value z p = 0 := by
    rw [← on_path (b:=lineAt w) (z:=z) rfl]
    exact dvd_iff_isRoot.mp (dvd_trans (dvd_pow_self _ (by decide : 2≠0)) ht.two)
  have hy : value z (partY p) ≠ 0 := by
    rw [← on_path (b:=lineAt w) (z:=z) rfl]
    exact ht.good
  have np : p ≠ 0 := fun h => ht.ne (by rw [h,eval_zero])
  obtain ⟨r,hr,⟨v,hv'⟩,e⟩ := prime_through np hv
  have hy' : ¬r ∣ partY p := by
    rintro ⟨a,ha⟩
    exact hy (by rw [ha,map_mul,e,zero_mul])
  have nv : (v.eval (lineAt w)).eval x ≠ 0 := by
    rw [on_path (z:=z) (b:=lineAt w) rfl]
    intro h
    apply hy
    rw [hv',partY,derivative_mul,map_add,map_mul,map_mul,h,e,mul_zero,zero_mul,add_zero]
  refine ⟨r,v,hr,hv',?_,nv,hy'⟩
  have t := ht.two
  have n := ht.ne
  rw [hv',eval_mul] at t n
  have f := (root_coprime nv).pow_left.dvd_of_dvd_mul_right t
  have de := (natDegree_le_of_dvd f (left_ne_zero_of_mul n)).trans (td_eval (lineAt_small w))
  simpa using de

theorem avoids_linear {r : Bi K} (hr : Prime r) (hd : 1 < td r) (s : Finset (K × K)) :
    ¬r ∣ ∏ v ∈ s, (X-C (lineAt v)) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact fun h => hr.not_unit (isUnit_of_dvd_one h)
  | @insert v s hn ih =>
    rw [prod_insert hn]
    intro h
    have e := degree_dvd ((hr.dvd_or_dvd h).resolve_right ih) (X_sub_C_ne_zero _)
    exact not_le_of_gt hd (e.trans ((td_sub_le ..).trans (by simpa using lineAt_small v)))

theorem Touch.vanish [IsAlgClosed K] (ht : Touch p w x) (ha : Almost (tangents p) B)
    {n : ℕ} (hn : td B ≤ n) {c : K[X]} (hc : (X-C x)^2 ∣ c-lineAt w)
    {k : ℕ} (hk : (X-C x)^k ∣ p.eval c) :
    (X-C x)^k ∣ (tangentNum p n B).eval c := by
  obtain ⟨r,v,hr,he,hd,hv,hy⟩ := ht.component
  let s := Set.Finite.toFinset ha
  have f : r ∣ tangentNum p n B * partY p * ∏ a ∈ s, (X - C (lineAt a)) := by
    apply prime_vanish hr
    intro z hz
    have hp : value z p = 0 := by rw [he,map_mul,hz,zero_mul]
    rw [map_mul,map_mul]
    by_cases dy : value z (partY p) = 0
    · rw [dy,mul_zero,zero_mul]
    have hz' : z ∈ chart p := ⟨hp,dy⟩
    by_cases b : value (dual p z) B = 0
    · rw [val_num hz' hn,b,zero_mul,zero_mul,zero_mul]
    have mem : dual p z ∈ s :=
      (Set.Finite.mem_toFinset ha).mpr ⟨⟨z,hz',rfl⟩,b⟩
    rw [map_prod,prod_eq_zero mem,mul_zero]
    simpa [value] using sub_eq_zero.mpr (through_dual hz')
  obtain ⟨a,ea⟩ := (hr.dvd_or_dvd ((hr.dvd_or_dvd f).resolve_right
    (avoids_linear hr hd s))).resolve_right hy
  have hvc : (v.eval c).eval x ≠ 0 := by rw [Pencil.eval_same (same_of_dvd hc)]; exact hv
  rw [he,eval_mul] at hk
  rw [ea,eval_mul]
  exact dvd_mul_of_dvd_left ((root_coprime hvc).pow_left.dvd_of_dvd_mul_right hk) _

end Larger

end OddSecants
