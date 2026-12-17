import CubeField

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V}

def U : J → Pt → ℤ
  | none, p => p.1
  | some _, p => p.2

def Z : J → Pt → ℤ
  | none, p => p.2
  | some s, p => p.1 - R s * p.2

def u : J → V → F
  | none, p => p.1
  | some _, p => p.2
def z : J → V → F
  | none, p => p.2
  | some s, p => p.1 - s * p.2
def base (p : Pt) : V := (p.1,p.2)
def mid (p : Pt) : V := (B p.1,B p.2)
def high (p : Pt) : V := (B (tail p.1),B (tail p.2))

theorem zu (e : z d a = z d b) (h : u d a = u d b) : a = b := by
  cases d with
  | none => exact Prod.ext h e
  | some i =>
    simp only [u,z] at e h
    rw [h] at e
    exact Prod.ext (sub_left_inj.mp e) h

theorem direction (a b : V) : ∃ d : J, z d a = z d b := by
  by_cases h : a.2 = b.2
  · exact ⟨none,h⟩
  refine ⟨some ((a.1-b.1)/(a.2-b.2)),?_⟩
  simp only [z]
  linear_combination -(div_mul_cancel₀ (a.1-b.1) (sub_ne_zero.mpr h))

theorem unique_dir (e : a ≠ b) : ∃! d : J, z d a = z d b := by
  obtain ⟨d,hd⟩ := direction a b
  refine ⟨d,hd,?_⟩
  intro j hj
  cases d <;> cases j
  · rfl
  · exact (e (zu hj hd)).elim
  · exact (e (zu hd hj)).elim
  · rename_i i j
    have h : a.2 ≠ b.2 := fun f => e (zu hd f)
    simp only [z] at hd hj
    have k : (j-i)*(a.2-b.2) = 0 := by linear_combination hd-hj
    exact congrArg some (sub_eq_zero.mp ((mul_eq_zero.mp k).resolve_right (sub_ne_zero.mpr h)))

@[simp] theorem cast_U (d : J) (p : Pt) : (U d p : F) = u d (base p) := by
  cases d <;> rfl
@[simp] theorem cast_Z (d : J) (p : Pt) : (Z d p : F) = z d (base p) := by
  cases d <;> simp [Z,z,base]
@[simp] theorem mid_U (d : J) (p : Pt) : B (U d p) = u d (mid p) := by cases d <;> rfl

theorem diff_mid (d : J) (h : base p = base q) :
    B (Z d p) - B (Z d q) = z d (mid p) - z d (mid q) := by
  cases d with
  | none => rfl
  | some s =>
    simp only [Z,z,mid]
    rw [b_lin (t:=R s) (congrArg Prod.fst h : (p.1:F) = q.1) (congrArg Prod.snd h : (p.2:F) = q.2),
      r_cast]
    ring
theorem eq_mid (d : J) (h : base p = base q) :
    B (Z d p) = B (Z d q) ↔ z d (mid p) = z d (mid q) := by
  rw [← sub_eq_zero, diff_mid d h, sub_eq_zero]

theorem diff_high (d : J) (h : base p = base q) (m : mid p = mid q) :
    B (tail (Z d p)) - B (tail (Z d q)) = z d (high p) - z d (high q) := by
  have a : (Z d p:F) = Z d q := by simp only [cast_Z,h]
  have b := (eq_mid d h).mpr (congrArg (z d) m)
  have k : tail (Z d p)-tail (Z d q) = 3 * (tail (tail (Z d p))-tail (tail (Z d q))) := by
    have s := split_low (tail (Z d p))
    have t := split_low (tail (Z d q))
    change ((tail (Z d p)):F) = tail (Z d q) at b
    rw [b] at s
    omega
  have w : Z d p-Z d q = 9 * (tail (tail (Z d p))-tail (tail (Z d q))) := by
    have s := split_low (Z d p)
    have t := split_low (Z d q)
    rw [a] at s
    omega
  cases d with
  | none => rfl
  | some t =>
    have h₁ : (p.1:F) = q.1 := congrArg Prod.fst h
    have h₂ : (p.2:F) = q.2 := congrArg Prod.snd h
    have m₁ : B p.1 = B q.1 := congrArg Prod.fst m
    have m₂ : B p.2 = B q.2 := congrArg Prod.snd m
    have w₁ := split_mid p.1
    have w₂ := split_mid p.2
    rw [h₁,m₁] at w₁
    rw [h₂,m₂] at w₂
    have e : tail (tail (Z (some t) p))-tail (tail (Z (some t) q)) =
        tail (tail p.1)-tail (tail q.1)-R t*(tail (tail p.2)-tail (tail q.2)) := by
      apply mul_left_cancel₀ (show (9:ℤ) ≠ 0 by decide)
      rw [← w]
      simp only [Z]
      linear_combination -w₁ + split_mid q.1 + R t*w₂ - R t*split_mid q.2
    simpa only [Int.cast_sub,Int.cast_mul,r_cast,B,z,high,sub_sub_sub_comm,mul_sub] using
      congrArg (fun x : ℤ => (x:F)) e

def T (d : J) (t : F) (p : Pt) : F := B (Z d p) - t * u d (base p)
def W (d : J) (t : F) (p : Pt) : F := B (tail (Z d p)-R t*U d p)
def L (d : J) (t k : F) (p : Pt) : F := W d t p - k * u d (base p)

theorem diff_w (d : J) (t : F) (h : base p = base q) (e : B (Z d p) = B (Z d q)) :
    W d t p - W d t q = B (tail (Z d p)) - B (tail (Z d q)) - t*(u d (mid p)-u d (mid q)) := by
  have a : (U d p:F) = U d q := by simp only [cast_U,h]
  unfold W
  rw [b_lin (t:=R t) (show (tail (Z d p):F) = tail (Z d q) from e) a,r_cast,mid_U,mid_U]

theorem line_of {t k : F} (z₁ : z d (base p) = z d (base q)) (z₂ : z d (base p) = z d (base r))
    (t₁ : T d t p = T d t q) (t₂ : T d t p = T d t r)
    (l₁ : L d t k p = L d t k q) (l₂ : L d t k p = L d t k r) : Line 27 27 p q r := by
  let m := 3*(R t+3*R k)
  have each (q : Pt) (e : z d (base p) = z d (base q)) (f : T d t p = T d t q)
      (g : L d t k p = L d t k q) : m * (U d q - U d p) ≡ Z d q - Z d p [ZMOD 27] := by
    have s (p : Pt) : (↑(tail (Z d p)-R t*U d p-3*(R k*U d p)) : F) = T d t p := by
      simp [T,B]
    have w (p : Pt) : B (tail (Z d p)-R t*U d p-3*(R k*U d p)) = L d t k p := by
      simp [b_sub,L,W]
    have h := mod9_step ((s p).trans (f.trans (s q).symm)) ((w p).trans (g.trans (w q).symm))
    have b := split_low (Z d p)
    rw [cast_Z,e,← cast_Z] at b
    rw [Int.modEq_iff_dvd] at h ⊢
    convert h using 1
    unfold m
    linear_combination b - split_low (Z d q)
  have a := each q z₁ t₁ l₁
  have b := each r z₂ t₂ l₂
  cases d with
  | none => exact ⟨1,m,⟨_,by rw [one_mul]; exact Int.ModEq.refl _,a⟩,
      ⟨_,by rw [one_mul]; exact Int.ModEq.refl _,b⟩⟩
  | some s =>
    refine ⟨R s + m,1,⟨q.2-p.2,?_,by rw [one_mul]⟩,r.2-p.2,?_,by rw [one_mul]⟩
    · convert a.add (Int.ModEq.refl (R s*(q.2-p.2))) using 1 <;> simp only [Z,U] <;> ring
    · convert b.add (Int.ModEq.refl (R s*(r.2-p.2))) using 1 <;> simp only [Z,U] <;> ring

end Cube27
