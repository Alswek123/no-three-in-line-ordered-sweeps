import Midpoints
import Prellberg

/-! A bound of order 1/n in absolute mass above the limiting line. -/

namespace Board.Grid
noncomputable section

def radius (n : ℕ) := (n:ℝ)/2

theorem level_window (n : ℕ) (e : ℤ) (r : Fin 4)
    (k : ℤ) (hk : k ∈ levels n e r) :
    -radius n ≤ (k:ℝ)+shift n e r-1/2 ∧ (k:ℝ)+shift n e r+1/2 ≤ radius n := by
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨⟨a,b⟩,⟨c,d⟩,i,j⟩ := board_info (n:=n) (e:=e) ⟨q,hq⟩
  unfold outer at a b c d
  unfold radius
  rcases (show r=0 ∨ r=1 ∨ r=2 ∨ r=3 by omega) with rfl|rfl|rfl|rfl
  · change -((n:ℝ)/2) ≤ (q.1:ℝ)+ -center n-1/2 ∧ (q.1:ℝ)+ -center n+1/2 ≤ (n:ℝ)/2
    constructor <;> linarith
  · change -((n:ℝ)/2) ≤ (q.2:ℝ)+ -center n-1/2 ∧ (q.2:ℝ)+ -center n+1/2 ≤ (n:ℝ)/2
    constructor <;> linarith
  · change -((n:ℝ)/2) ≤ (level e 2 q:ℝ)+shift n e 2-1/2 ∧
      (level e 2 q:ℝ)+shift n e 2+1/2 ≤ (n:ℝ)/2
    rw [i]
    constructor <;> linarith
  · change -((n:ℝ)/2) ≤ (level e 3 q:ℝ)+shift n e 3-1/2 ∧
      (level e 3 q:ℝ)+shift n e 3+1/2 ≤ (n:ℝ)/2
    rw [j]
    constructor <;> linarith

def gridPrices (n : ℕ) (e : ℤ) (P Q : ℝ → ℝ) (r : Fin 4) (k : ℤ) :=
  (if r.val < 2 then Q else P) (((k:ℝ)+shift n e r)/radius n)

theorem grid_pos {n : ℕ} {e : ℤ} {P Q : ℝ → ℝ}
    (hp : ∀ t, 0 ≤ P t) (hq : ∀ t, 0 ≤ Q t) :
    ∀ r k, 0 ≤ gridPrices n e P Q r k := by
  intro r k
  unfold gridPrices
  split
  · exact hq _
  · exact hp _

theorem site_fees {n : ℕ} (hn : 1 ≤ n) {e : ℤ} (q : Site n e) :
    ∃ a b : ℝ, |a| ≤ 1 ∧ |b| ≤ 1 ∧ ∀ P Q : ℝ → ℝ,
      cost4 (gridPrices n e P Q) e q.val.1 q.val.2 =
        Q a+Q b+P ((a+b)/2)+P ((a-b)/2) := by
  have hr : 0 < radius n := by unfold radius; positivity
  obtain ⟨⟨a,b⟩,⟨c,d⟩,i,j⟩ := board_info q
  unfold outer at a b c d
  let x := (q.val.1:ℝ)-center n
  let y := (q.val.2:ℝ)-center n
  have u : |x/radius n| ≤ 1 := by
    rw [abs_le,le_div_iff₀ hr,div_le_iff₀ hr]
    unfold x radius
    constructor <;> linarith
  have v : |y/radius n| ≤ 1 := by
    rw [abs_le,le_div_iff₀ hr,div_le_iff₀ hr]
    unfold y radius
    constructor <;> linarith
  refine ⟨_,_,u,v,fun P Q => ?_⟩
  change Q (x/radius n)+Q (y/radius n)+
    P (((level e 2 q.val:ℝ)+shift n e 2)/radius n)+
    P (((level e 3 q.val:ℝ)+shift n e 3)/radius n) = _
  rw [i,j]
  change Q (x/radius n)+Q (y/radius n)+
    P (((x+y)/2)/radius n)+P (((x-y)/2)/radius n) = _
  rw [div_right_comm (x+y),div_right_comm (x-y),add_div x y,sub_div x y]

theorem grid_valid {n : ℕ} (hn : 1 ≤ n) (e : ℤ) {P Q : ℝ → ℝ}
    (hp : ∀ t, 0 ≤ P t) (hq : ∀ t, 0 ≤ Q t)
    (h : SquareCover Q Q P P) : GridCover n e (gridPrices n e P Q) := by
  refine ⟨grid_pos hp hq,fun q => ?_⟩
  obtain ⟨a,b,u,v,H⟩ := site_fees hn q
  rw [H]
  exact h _ _ u v

theorem rate_cost {n : ℕ} (hn : 1 ≤ n) (e : ℤ) {P Q : ℝ → ℝ}
    (hp : ValidPrice P) (hq : ValidPrice Q) {c : ℝ} (hc : 0 ≤ c)
    (a : MidBound P c) (b : MidBound Q 0) :
    invoice n e (gridPrices n e P Q) ≤
      n*(toll Q+toll Q+toll P+toll P)+4*c/(3*n) := by
  have hr : 0 < radius n := by unfold radius; positivity
  have u := add_le_add (add_le_add (add_le_add
    (sample_cost hq b le_rfl _ _ hr (level_window n e 0))
    (sample_cost hq b le_rfl _ _ hr (level_window n e 1)))
    (sample_cost hp a hc _ _ hr (level_window n e 2)))
    (sample_cost hp a hc _ _ hr (level_window n e 3))
  rw [invoice,Fin.sum_univ_four]
  refine (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  apply le_of_eq
  unfold radius
  ring

theorem upper_rate (r : Root) (n : ℕ) (hn : 1 ≤ n) (e : ℤ) :
    optimum n e ≤ (n:ℝ)*alpha r + 17/(10*n) := by
  obtain ⟨u,hExact,⟨hp,hq,pp,pq,h⟩,mass⟩ := profile_attain r
  have v := grid_valid hn e (P:=expandFee fun t => u.priceP t/u.target)
    (Q:=expandFee fun t => u.priceQ t/u.target)
    (fun _ => div_nonneg (u.posP _) u.posTarget.le)
    (fun _ => div_nonneg (u.posQ _) u.posTarget.le)
    (expand_cover h)
  have t := rate_cost hn e (expand_valid hp pp) (expand_valid hq pq)
    (div_nonneg zero_le_one u.posTarget.le) (p_bound u) (q_bound u)
  obtain ⟨w,hw,hg⟩ := (maximum n e).1
  rw [← hg]
  refine (weak_dual v hw).trans (t.trans ?_)
  rw [expand_cost hp,expand_cost hq]
  unfold expense at mass
  rw [← mass]
  apply add_le_add
  · exact le_of_eq (by ring)
  · have hn' : 0 < (n:ℝ) := by positivity
    have ht := u.posTarget
    have a := u.target_lower hExact.narrow
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right a hn'.le,hn']

end
end Board.Grid

open Board Board.Grid
namespace Prellberg

theorem refined_upper :
    ∃ z : ℝ, middleRoot z ∧
      ∀ n : ℕ, 1 ≤ n → ∀ e : ℤ, (e=0 ∨ e=1) →
        Lmono n e ≤ (n:ℝ)*z + 17/(10*n) := by
  obtain ⟨r⟩ := rootExists
  refine ⟨alpha r,root_order r,?_⟩
  intro n hn e he
  rw [lp_eq n he]
  exact upper_rate r n hn e

#print axioms Prellberg.refined_upper
end Prellberg
