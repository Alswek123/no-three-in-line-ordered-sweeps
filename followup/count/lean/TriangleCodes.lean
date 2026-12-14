import SparseUpper
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Finset.Powerset
open Finset
noncomputable section
namespace Reveal
namespace Sparse

variable {n : ℕ}

abbrev Triple (n : ℕ) := Site n × Site n × Site n

def flat (r x y : Site n) : Prop :=
    ((x.1.val:ℤ) - r.1.val) * ((y.2.val:ℤ) - r.2.val) =
    ((x.2.val:ℤ) - r.2.val) * ((y.1.val:ℤ) - r.1.val)

def triangles (n : ℕ) : Finset (Triple n) := by
  classical
  exact univ.filter fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
    flat p.1 p.2.1 p.2.2

@[simp] theorem isTriangle {r x y : Site n} :
    (r,x,y) ∈ triangles n ↔ r ≠ x ∧ r ≠ y ∧ x ≠ y ∧ flat r x y := by
  simp [triangles]

def delta (r x : Fin n) := ((x.val:ℤ)-r.val).natAbs

def place (r : Fin n) (b : Bool) (d : ℕ) : Fin n :=
  let v := if b then r.val + d else r.val - d
  if h : v < n then ⟨v,h⟩ else r

theorem sign_exists (r x : Fin n) : ∃ b, place r b (delta r x) = x := by
  by_cases e : r.val ≤ x.val
  · refine ⟨true, ?_⟩
    have eq : r.val + delta r x = x.val := by unfold delta; omega
    simp [place,eq,x.isLt]
  · refine ⟨false, ?_⟩
    have eq : r.val - delta r x = x.val := by unfold delta; omega
    simp [place,eq,x.isLt]

theorem factor_pair {u v w z : ℕ}
    (hu : u ≤ n) (hw : w ≤ n) (hv : v ≤ u) (up : 0 < u)
    (wp : 0 < w ∨ 0 < z) (eq : u*z = v*w) :
    ∃ b a g h : ℕ, (0 < b ∧ b ≤ n) ∧ a ≤ b ∧
      (0 < g ∧ g ≤ n/b) ∧ (0 < h ∧ h ≤ n/b) ∧
      g*b = u ∧ g*a = v ∧ h*b = w ∧ h*a = z := by
  let g := u.gcd v
  let b := u/g
  let a := v/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left v up
  have gu : g*b = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have gv : g*a = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  have bp : 0 < b := Nat.pos_of_ne_zero fun e => by rw [e,mul_zero] at gu;omega
  have bn : b ≤ n := (Nat.div_le_self u g).trans hu
  have ab : a ≤ b := Nat.le_of_mul_le_mul_left (by rw [gu,gv];exact hv) gp
  have hc : b.Coprime a := Nat.coprime_div_gcd_div_gcd gp
  have e : b*z = a*w := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [← mul_assoc,gu,← mul_assoc,gv]
    exact eq
  obtain ⟨h,wh⟩ := hc.dvd_of_dvd_mul_left (show b ∣ a*w by rw [← e];exact dvd_mul_right b z)
  have hz : h*a = z := by
    apply Nat.eq_of_mul_eq_mul_left bp
    rw [e,wh]; ring
  have hp : 0 < h := Nat.pos_of_ne_zero fun f => by rw [f,mul_zero] at wh;rw [f,zero_mul] at hz;omega
  exact ⟨b,a,g,h,⟨bp,bn⟩,ab,⟨gp,(Nat.le_div_iff_mul_le bp).mpr (gu.le.trans hu)⟩,
    ⟨hp,(Nat.le_div_iff_mul_le bp).mpr (by rw [mul_comm,← wh];exact hw)⟩,
    gu,gv,by rw [mul_comm,← wh],hz⟩

abbrev Flags := Bool × Bool × Bool × Bool × Bool
abbrev Code (n : ℕ) := Site n × Flags × ℕ × ℕ × ℕ

def codes (n b : ℕ) : Finset (Code n) :=
  univ ×ˢ univ ×ˢ range (b+1) ×ˢ Ioc 0 (n/b) ×ˢ Ioc 0 (n/b)

def decode (b : ℕ) (c : Code n) : Triple n :=
  let (r,(sw,s,t,p,q),a,g,h) := c
  let x := if sw then a else b
  let y := if sw then b else a
  (r, (place r.1 s (g*x),place r.2 t (g*y)), (place r.1 p (h*x),place r.2 q (h*y)))

theorem cover :
    triangles n ⊆ (Ioc 0 n).biUnion (fun b => (codes n b).image (decode b)) := by
  rintro ⟨r,x,y⟩ ht
  obtain ⟨rx,ry,_,eq⟩ := isTriangle.mp ht
  have ex : 0 < delta r.1 x.1 ∨ 0 < delta r.2 x.2 := by
    by_contra! e
    exact rx (Prod.ext (Fin.ext (by unfold delta at e;omega)) (Fin.ext (by unfold delta at e;omega)))
  have ey : 0 < delta r.1 y.1 ∨ 0 < delta r.2 y.2 := by
    by_contra! e
    exact ry (Prod.ext (Fin.ext (by unfold delta at e;omega)) (Fin.ext (by unfold delta at e;omega)))
  have lim (i j : Fin n) : delta i j ≤ n := by unfold delta; omega
  have e : delta r.1 x.1 * delta r.2 y.2 = delta r.2 x.2 * delta r.1 y.1 := by
    unfold delta
    rw [← Int.natAbs_mul,← Int.natAbs_mul,show _ = _ from eq]
  obtain ⟨s,hs⟩ := sign_exists r.1 x.1
  obtain ⟨t,ht⟩ := sign_exists r.2 x.2
  obtain ⟨p,hp⟩ := sign_exists r.1 y.1
  obtain ⟨q,hq⟩ := sign_exists r.2 y.2
  rw [mem_biUnion]
  rcases le_total (delta r.2 x.2) (delta r.1 x.1) with hv | hv
  · obtain ⟨b,a,g,h,hb,ha,hg,hh,u,v,w,z⟩ :=
      factor_pair (lim _ _) (lim _ _) hv (by omega) ey e
    refine ⟨b,mem_Ioc.mpr hb,mem_image.mpr ⟨(r,(false,s,t,p,q),a,g,h),?_,?_⟩⟩
    · simp [codes,Nat.lt_succ_of_le ha,hg.1,hg.2,hh.1,hh.2]
    · simp [decode,u,v,w,z,hs,ht,hp,hq]
  · obtain ⟨b,a,g,h,hb,ha,hg,hh,u,v,w,z⟩ :=
      factor_pair (lim _ _) (lim _ _) hv (by omega) ey.symm e.symm
    refine ⟨b,mem_Ioc.mpr hb,mem_image.mpr ⟨(r,(true,s,t,p,q),a,g,h),?_,?_⟩⟩
    · simp [codes,Nat.lt_succ_of_le ha,hg.1,hg.2,hh.1,hh.2]
    · simp [decode,u,v,w,z,hs,ht,hp,hq]

end Sparse
end Reveal
