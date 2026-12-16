import CyclicVanish
import CyclicOval

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


variable {F : Type*} [Field F] [Fintype F]

def quad (a b c d e g x y z : F) :=
  a*y^2+b*x*y+c*x^2+d*y*z+e*x*z+g*z^2

omit [Fintype F] in
theorem expands (T : Vec F →ₗ[F] Vec F) :
    ∃ a b c d e g : F, ∀ x y z : F,
      parabEq (T (x,y,z)) ↔ quad a b c d e g x y z = 0 := by
  let p : Vec F := (1,0,0)
  let u : Vec F := (0,1,0)
  let r : Vec F := (0,0,1)
  let h := fun v : Vec F => (T v).1^2-(T v).2.1*(T v).2.2
  let m := fun v w : Vec F => 2*(T v).1*(T w).1-
    (T v).2.1*(T w).2.2-(T v).2.2*(T w).2.1
  refine ⟨h u,m p u,h p,m u r,m p r,h r,?_⟩
  intro x y z
  have eq : (x,y,z) = x • p + y • u + z • r := by simp [p,u,r]
  rw [parabEq,← sub_eq_zero,eq,map_add,map_add,map_smul,map_smul,map_smul]
  apply iff_of_eq
  apply congrArg (fun w : F => w = 0)
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,h,m,quad]
  ring

omit [Fintype F] in
theorem forces {a b c d e g A B C : F} (ha : A ≠ 0)
    {S : Finset F} (size : 4 < S.card)
    (h : ∀ t ∈ S, quad a b c d e g t (A*t^2+B*t+C) 1 = 0) :
    ∀ x y z : F, quad a b c d e g x y z = d*(y*z-A*x^2-B*x*z-C*z^2) := by
  have k (t : F) (ht : t ∈ S) :
      (a*A^2)*t^4+(2*a*A*B+b*A)*t^3+(a*(B^2+2*A*C)+b*B+c+d*A)*t^2+
        (2*a*B*C+b*C+d*B+e)*t+(a*C^2+d*C+g) = 0 := by
    unfold quad at h
    linear_combination h t ht
  obtain ⟨w,r,u,v,l⟩ := Vanish.deg4 size k
  have za := (mul_eq_zero.mp w).resolve_right (pow_ne_zero 2 ha)
  subst a
  simp only [mul_zero,zero_mul,zero_add] at r
  have zb := (mul_eq_zero.mp r).resolve_right ha
  subst b
  simp only [mul_zero,zero_mul,zero_add] at u v l
  intro x y z
  unfold quad
  linear_combination x^2*u + (x*z)*v + z^2*l

open Oval in
theorem conic_five (T : Vec F →ₗ[F] Vec F) (inj : Function.Injective T)
    {A B C : F} (ha : A ≠ 0) {S : Finset F} (size : 4 < S.card)
    (h : ∀ t ∈ S, parabEq (T (liftPt (t,A*t^2+B*t+C)))) :
    ∀ p : F × F, parabEq (T (liftPt p)) → p.2 = A*p.1^2 + B*p.1 + C := by
  obtain ⟨a,b,c,d,e,g,hq⟩ := expands T
  have v := forces (a:=a) (b:=b) (c:=c) (d:=d) (e:=e) (g:=g)
    (B:=B) (C:=C) ha size (fun t ht => (hq _ _ _).mp (h t ht))
  have nd : d ≠ 0 := by
    intro hd
    obtain ⟨⟨x,y,z⟩,he⟩ := Finite.surjective_of_injective inj (1,0,0)
    have zz := (hq x y z).mpr (by rw [v,hd,zero_mul])
    simp [he,parabEq] at zz
  rintro ⟨x,y⟩ hp
  have he := (hq x y 1).mp hp
  rw [v] at he
  have eq := (mul_eq_zero.mp he).resolve_left nd
  change y = A*x^2+B*x+C
  linear_combination eq

end CyclicTriples
