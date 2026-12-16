import CyclicSmallPrime

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

namespace Separated
variable {F K : Type*} [Field F] [Field K] [Fintype F] [Fintype K]
variable {f : F × K → F × K}
variable (h : Separated (west f) (east f))
include h

theorem parallel_big (odd : Odd (Fintype.card K))
    (size : Fintype.card F+1 < Fintype.card K) (l : AffLine F) :
    2 < (affThrough (west f) l).card := by
  obtain ⟨m,r⟩ := l
  let s := fun a => affThrough (west f) (m,a)
  have H : Fintype.card F * Fintype.card K = ∑ a, (s a).card := by
    rw [← Fintype.card_prod,← card_univ]
    exact card_eq_sum_card_fiberwise (s:=univ) (t:=univ)
      (f:=fun x => intercept m (west f x)) (fun _ _ => mem_univ _)
  have up (a : F) : (s a).card ≤ Fintype.card K+1 := by
    rw [← Fintype.card_coe]
    exact (h.cap_line (m,a)).bound odd
  have h1 : ∑ a ∈ univ.erase r, (s a).card ≤
      ∑ _a ∈ (univ : Finset F).erase r, (Fintype.card K+1) :=
    sum_le_sum fun a _ => up a
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ] at h1
  rw [← add_sum_erase _ (fun a => (s a).card) (mem_univ r)] at H
  have he : Fintype.card F - 1 + 1 = Fintype.card F :=
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr inferInstance)
  have hw := congrArg (fun a => a*(Fintype.card K+1)) he
  change 2 < (s r).card
  nlinarith only [h1,hw,H,size]

theorem east_inj (odd : Odd (Fintype.card K))
    (size : Fintype.card F+1 < Fintype.card K) : Function.Injective (east f) := by
  intro i j e
  obtain ⟨m,t⟩ := shared_direction (west f i) (west f j)
  let l := (m,intercept m (west f i))
  have a : i ∈ affThrough (west f) l := mem_aff.mpr rfl
  have b : j ∈ affThrough (west f) l := mem_aff.mpr t.symm
  have k := (h.cap_line l).inj (by rw [Fintype.card_coe];exact h.parallel_big odd size l)
  exact congrArg Subtype.val (k (show _
    from (show east f (⟨i,a⟩ : ↥(affThrough (west f) l)).val =
      east f (⟨j,b⟩ : ↥(affThrough (west f) l)).val from e)))
end Separated

namespace Cross
variable {F K : Type*} [Field F] [Field K]
def sq (x : K) := x^2
def par (a c x : K) := a*x^2+c
def quad (a b c x : K) := a*x^2+b*x+c
def tagged (f : F × K → F × K) (t : K) (a : F) (x : K) := (f (a,x+t)).1

structure Chart (K : Type*) where
  t : K
  A : K
  B : K
  C : K

def Represents (f : F × K → F × K) (r : Chart K) (a : F) (u : K → K) :=
  ∀ x, (f (a,x+r.t)).2 = r.A*u x+r.B*x+r.C

def apart (u v : K → K) : Prop := ∀ i, u i ≠ v i
def miss (u v : K → K) (i j : K) : Prop :=
  ∀ x : K, det (i,u i) (j,u j) (x,v x) ≠ 0
def proper (u v : K → K) (c : K → F) : Prop :=
  ∀ i j, i ≠ j → c i = c j → miss u v i j

variable {f : F × K → F × K} {r : Chart K} {a b c : F} {u v w : K → K}

omit [Field F] in
theorem distinct (hh : Function.Injective (east f)) (ab : a ≠ b)
    (h₁ : Represents f r a u) (h₂ : Represents f r b v) : apart u v := by
  intro x e
  apply ab
  have h : east f (a,x+r.t) = east f (b,x+r.t) :=
    Prod.ext rfl (by simp only [east,h₁ x,h₂ x,e])
  exact congrArg Prod.fst (hh h)

omit [Field F] in
theorem transform (h₁ : Represents f r a u) (h₂ : Represents f r b v)
    (h₃ : Represents f r c w) (x y z : K) :
    det (east f (a,x+r.t)) (east f (b,y+r.t)) (east f (c,z+r.t)) =
    r.A*det (x,u x) (y,v y) (z,w z) := by
  simp only [east,det,h₁ x,h₂ y,h₃ z]
  ring

theorem coloring (h : Separated (west f) (east f)) (ab : a ≠ b)
    (h₁ : Represents f r a u) (h₂ : Represents f r b v) :
    proper u v (tagged f r.t a) := by
  intro x y xy hv z hs
  unfold tagged at hv
  apply h (a,x+r.t) (a,y+r.t) (b,z+r.t) (by simp [xy]) (by simp [ab]) (by simp [ab])
    (by simp [det,west,hv])
  rw [transform h₁ h₁ h₂,hs,mul_zero]

end Cross

end CyclicTriples
