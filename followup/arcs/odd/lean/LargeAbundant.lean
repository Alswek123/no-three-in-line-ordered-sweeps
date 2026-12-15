import LargeRegular

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

def coords (b : K[X]) : K × K := (b.coeff 1,b.coeff 0)

@[simp] theorem line_coords {b : K[X]} (h : b.natDegree ≤ 1) :
    lineAt (coords b) = b := (eq_X_add_C_of_natDegree_le_one h).symm

@[simp] theorem coords_line (w : K × K) : coords (lineAt w) = w := by
  simp [coords,lineAt,coeff_C_mul]

theorem root_count [IsAlgClosed K] {p : K[X]} (hp : 0 < p.natDegree)
    (h : ∀ x, p.eval x = 0 → (X-C x)^2 ∣ p ∧ ¬(X-C x)^3 ∣ p) :
    p.natDegree = 2*p.roots.toFinset.card := by
  have np : p ≠ 0 := by rintro rfl; simp at hp
  have e := Multiset.toFinset_sum_count_eq p.roots
  rw [splits_iff_card_roots.mp (IsAlgClosed.splits p)] at e
  have hh : ∀ x ∈ p.roots.toFinset, p.roots.count x = 2 := by
    intro x hx
    obtain ⟨d,k⟩ := h x ((mem_roots np).mp (Multiset.mem_toFinset.mp hx))
    rw [count_roots]
    have dl := (le_rootMultiplicity_iff np).mpr d
    have kl := mt (le_rootMultiplicity_iff np).mp k
    omega
  rw [sum_congr rfl (g:=fun _ => 2) hh] at e
  simpa [Nat.mul_comm] using e.symm

variable {ι : Type*} [Fintype ι] {P : Pencil ι K} {B : Finset K}
variable {a : ℕ} {i j : ι} {w : K × K} {x : K}

namespace Pair
variable (Q : Pair P B a)

variable {r v : Bi K}

theorem abundant [IsAlgClosed K] {q : ℕ} (hq : RangeQ a q) (hm : Fintype.card ι = q+1+a)
    (e : Q.g = r*v^2) (sr : Squarefree r) (hr : 0 < td r) :
    4*(td r)^2+2 < (Q.regular r).card := by
  have h := Q.reg_count e sr hr
  have d := degree_dvd (show r ∣ Q.g from ⟨_,e⟩) Q.gn
  have := Q.gd
  have dl : td r ≤ 2*a+2 := by omega
  have ta := Nat.mul_le_mul (Nat.mul_le_mul_left 4 dl) (le_refl (4*a))
  have tb := Nat.mul_le_mul dl (show td r-1 ≤ 2*a+1 by omega)
  have tc := Nat.pow_le_pow_left dl 2
  unfold RangeQ at hq
  nlinarith

theorem reg_contact [IsAlgClosed K] (e : Q.g = r*v^2) (hr : 0 < td r)
    (hi : i ∈ Q.regular r) :
    td r = 2*((r.eval (P.L.line i)).roots.toFinset.card) ∧
    Contacts r (coords (P.L.line i)) (td r / 2) := by
  obtain ⟨he,h⟩ := Q.reg_info e hi
  have ne := hr.trans_eq he.symm
  have hn : r.eval (P.L.line i) ≠ 0 := by intro t;rw [t,natDegree_zero] at ne;omega
  have f := root_count ne (fun x hx => ⟨(h x hx).1,(h x hx).2.1⟩)
  refine ⟨he.symm.trans f,_,show td r/2 ≤ (r.eval (P.L.line i)).roots.toFinset.card by omega,?_⟩
  intro x hx
  obtain ⟨d,d',k⟩ := h x ((mem_roots hn).mp (Multiset.mem_toFinset.mp hx))
  constructor <;> rw [line_coords (P.L.small i)] <;> assumption

end Pair

end Larger

end OddSecants
