import EqHub
noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1200000
open scoped Classical

/-- Four distinct nodes cannot have equal squared derivatives of
their monic node polynomial in odd characteristic. -/
def pairSum (a b c d : K) := (a-c)*(a-d)+(b-c)*(b-d)

theorem pair_split {a b c d : K} (ab : a ≠ b)
    (e : ((a-b)*(a-c)*(a-d))^2 = ((b-a)*(b-c)*(b-d))^2) :
    a+b=c+d ∨ pairSum a b c d = 0 := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · right
    apply mul_left_cancel₀ (sub_ne_zero.mpr ab)
    unfold pairSum
    linear_combination h
  left
  apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr ab))
  linear_combination h

theorem pair_diff {a b c d : K} (cd : c ≠ d)
    (x : pairSum a c b d = 0) (y : pairSum a d b c = 0) : a+c+d=3*b := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr cd)
  unfold pairSum at x y
  linear_combination x-y

theorem pair_force {a b c d : K} (ht : (2:K) ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (cd : c ≠ d)
    (x : a+b=c+d ∨ pairSum a b c d = 0)
    (y : a+c=b+d ∨ pairSum a c b d = 0)
    (z : a+d=b+c ∨ pairSum a d b c = 0) : pairSum a b c d = 0 := by
  rcases x with h|h
  · exfalso
    rcases y with j|j
    · exact mul_ne_zero ht (sub_ne_zero.mpr ad) (by linear_combination h+j)
    rcases z with k|k
    · exact mul_ne_zero ht (sub_ne_zero.mpr ac) (by linear_combination h+k)
    have t := pair_diff cd j k
    exact mul_ne_zero ht (sub_ne_zero.mpr ab) (by linear_combination h+t)
  exact h

theorem four_nodes {a b c d : K} (ht : (2:K) ≠ 0)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (x : ((a-b)*(a-c)*(a-d))^2 = ((b-a)*(b-c)*(b-d))^2)
    (y : ((a-c)*(a-b)*(a-d))^2 = ((c-a)*(c-b)*(c-d))^2)
    (z : ((a-d)*(a-b)*(a-c))^2 = ((d-a)*(d-b)*(d-c))^2) : False := by
  have X := pair_split ab x
  have Y := pair_split ac y
  have Z := pair_split ad z
  have sw (v w : K) : pairSum a v w b = pairSum a v b w := by unfold pairSum; ring
  have sw' (v w : K) : a+v=w+b ∨ pairSum a v w b = 0 ↔
      a+v=b+w ∨ pairSum a v b w = 0 := by rw [add_comm w,sw]
  have A := pair_force ht ab ac ad cd X Y Z
  have B := pair_force ht ac ab ad bd Y X ((sw' d c).mpr Z)
  have C := pair_force ht ad ab ac bc Z
    (by rw [add_comm d c,show pairSum a b d c = pairSum a b c d by unfold pairSum;ring];exact X)
    ((sw' c d).mpr Y)
  have t := pair_diff cd B C
  have u := pair_diff bd A (show pairSum a d c b = 0 by rw [sw];exact C)
  exact mul_ne_zero (mul_ne_zero ht ht) (sub_ne_zero.mpr bc) (by linear_combination u-t)

variable {ι : Type*}
def nodeProd (s : Finset ι) (m : ι → K) (i : ι) := ∏ k ∈ s.erase i, (m i - m k)

theorem four_impossible (ht : (2:K) ≠ 0) (s : Finset ι) (m : ι → K)
    (h : s.card = 4) (inj : Set.InjOn m s) (r : K)
    (same : ∀ i ∈ s, (nodeProd s m i)^2 = r) : False := by
  obtain ⟨a,t,ha,eq,h3⟩ := card_eq_succ_iff_cons.mp h
  obtain ⟨b,c,d,bc,bd,cd,rfl⟩ := card_eq_three.mp h3
  rw [cons_eq_insert] at eq
  subst s
  simp only [mem_insert,mem_singleton,not_or] at ha
  obtain ⟨ab,ac,ad⟩ := ha
  have A := same a (by simp)
  have B := same b (by simp)
  have C := same c (by simp)
  have D := same d (by simp)
  simp [nodeProd,erase_insert_of_ne,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,
    Ne.symm bc,Ne.symm bd,Ne.symm cd,← mul_assoc] at A B C D
  have n {x y : ι} (hx : x ∈ ({a,b,c,d} : Finset ι))
      (hy : y ∈ ({a,b,c,d} : Finset ι)) (ne : x ≠ y) : m x ≠ m y :=
    fun e => ne (inj hx hy e)
  apply four_nodes ht (n (by simp) (by simp) ab) (n (by simp) (by simp) ac)
    (n (by simp) (by simp) ad) (n (by simp) (by simp) bc)
    (n (by simp) (by simp) bd) (n (by simp) (by simp) cd)
  · exact A.trans B.symm
  · rw [mul_comm (m a - m c) (m a - m b)]
    exact A.trans C.symm
  · rw [mul_comm (m a - m d) (m a - m b),mul_assoc,mul_comm (m a - m d),← mul_assoc]
    exact A.trans D.symm
theorem scaled_nodes (ht : (2:K) ≠ 0) (s : Finset ι) (m d : ι → K)
    (hs : s.card = 4) (inj : Set.InjOn m s) {p t v r : K}
    (formula : ∀ i ∈ s, d i = p + t*(m i-v)) (pn : p ≠ 0)
    (dn : ∀ i ∈ s, d i ≠ 0)
    (same : ∀ i ∈ s, (nodeProd s m i)^2 = r * (d i)^4) : False := by
  let f := fun i => (m i-v)/d i
  have ce (i) (hi : i ∈ s) (k) (hk : k ∈ s) :
      (f i-f k)*d i*d k = (m i-m k)*p := by
    dsimp [f]
    field_simp [dn i hi,dn k hk]
    rw [formula i hi,formula k hk]
    ring
  have fi : Set.InjOn f s := by
    intro i hi k hk e
    apply inj hi hk
    have h := ce i hi k hk
    rw [e,sub_self,zero_mul,zero_mul] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_right pn)
  let D := ∏ i ∈ s,d i
  have n : D ≠ 0 := prod_ne_zero_iff.mpr dn
  apply four_impossible ht s f hs fi (r*(p^3)^2/D^2)
  intro i hi
  have e := prod_congr (s₁:=s.erase i) rfl (fun k hk => ce i hi k (mem_erase.mp hk).2)
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,
    card_erase_of_mem hi,hs] at e
  have e' : nodeProd s f i * D * d i ^ 2 = nodeProd s m i * p^3 := by
    unfold D nodeProd
    rw [← mul_prod_erase s d hi]
    convert e using 1
    ring
  rw [eq_div_iff (pow_ne_zero 2 n)]
  apply mul_right_cancel₀ (pow_ne_zero 4 (dn i hi))
  linear_combination (norm := ring) (nodeProd s f i * D * d i ^ 2 + nodeProd s m i * p^3) * e' +
    (p^3)^2 * same i hi
end OddSecants
