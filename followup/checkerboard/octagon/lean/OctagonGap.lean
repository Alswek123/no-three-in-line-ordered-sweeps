import OctagonAverage
import OctagonStability

open Filter Topology
namespace CheckSquare
open Board Prellberg
noncomputable section

variable {n m b : ℕ} {r : Root} {η : ℝ}

theorem ordinary_cap (a k : ℕ) : most (octagon a k) ≤ F a := by
  obtain ⟨S,h,l,c⟩ := isMax (octagon a k)
  rw [← c]
  exact bound (B:=square a) (h.trans (Finset.filter_subset _ _)) l

theorem band_bound (h : Band r n m b) (hm : b ≤ m)
    (hf : ∀ a : ℕ, m-b ≤ a → a ≤ m+b → (F a:ℝ) ≤ (2-η)*a) :
    (D n:ℝ) + intensity n b * (2*b*(η*m-b-3)) ≤ (n:ℝ)*alpha r + 17/(10*n) := by
  have p : pairCount m b F ≤ (b:ℝ)*((2-η)*(2*m)) := by
    calc
      _ ≤ ∑ _j ∈ Finset.range b, (2-η)*(2*(m:ℝ)) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        have H := add_le_add (hf (m+j+1) (by omega) (by omega))
          (hf (m-(j+1)) (by omega) (by omega))
        refine H.trans (le_of_eq ?_)
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      _ = _ := by simp
  have q := across_scales h (k:=n+1) le_rfl (fun a => ordinary_cap a (n+1))
  refine le_trans ?_ q
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [p]) h.nn)

theorem scaled_band (r : Root) (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 0.4) :
    Band r n (width (alpha r) n) (scaled t n) := by
  have l := width_spec r hn 0
  refine ⟨hn,?_,l.lo,l.hi⟩
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith only [scaled_le ht n,mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg n)]

theorem width_rate (r : Root) :
    Tendsto (fun n : ℕ => (width (alpha r) n:ℝ)/n) atTop (𝓝 (alpha r/2)) := by
  have a := alpha_pos r
  have v := (scaled_rate (show 0 < alpha r/2 by positivity)).add
    tendsto_one_div_atTop_nhds_zero_nat
  rw [add_zero] at v
  simpa only [width,scaled,Nat.cast_add,Nat.cast_one,add_div] using v

def loss (z η : ℝ) := 2*steep (η*z/4)*(η*z/4)^2

/-- Eventual loss of η per row on ordinary squares forces explicit loss on a colour. -/
theorem quadratic_gap (r : Root) (hη : 0 < η) (h1 : η ≤ 1)
    (hF : ∀ᶠ m : ℕ in atTop, (F m:ℝ) ≤ (2-η)*m) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (D n:ℝ)/n < alpha r - loss (alpha r) η + ε := by
  let t := η*alpha r/4
  have ha := alpha_pos r
  have ht : 0 < t := by unfold t; positivity
  have p := mul_le_mul_of_nonneg_right h1 ha.le
  have ht' : t ≤ 0.4 := by unfold t; linarith only [p,(alpha_range r).2]
  have hlt : t < alpha r/2 := by unfold t; linarith only [p,ha]
  obtain ⟨M,hM⟩ := eventually_atTop.1 hF
  have v := scaled_rate ht
  have u := width_rate r
  have g := tendsto_one_div_atTop_nhds_zero_nat
  have s : Tendsto (fun n : ℕ => steep ((scaled t n:ℝ)/n)) atTop (𝓝 (steep t)) :=
    tendsto_const_nhds.sub (v.const_mul 1.26)
  have e0 := (g.const_mul 2).sub ((s.mul (v.const_mul 2)).mul
    (((u.const_mul η).sub v).sub (g.const_mul 3)))
  have eq : 2*0-steep t*(2*t)*(η*(alpha r/2)-t-3*0) = -loss (alpha r) η := by
    unfold loss t
    ring
  rw [eq] at e0
  intro ε hε
  filter_upwards [e0.eventually_lt_const
    (show -loss (alpha r) η < -loss (alpha r) η + ε by linarith),
    room hlt M,eventually_ge_atTop 1] with n c a hn
  let m := width (alpha r) n
  let b := scaled t n
  have h : Band r n m b := scaled_band r hn ht ht'
  have v0 : 0 < (n:ℝ) := by positivity
  have b0 : (b:ℝ)+M ≤ m := by linarith only [h.hi,scaled_le ht n,a]
  have b1 : b+M ≤ m := by exact_mod_cast b0
  have q := band_bound h (by omega) (fun j hj _ => hM j (by omega))
  have y : 17/(10*(n:ℝ)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [(show (1:ℝ) ≤ n by exact_mod_cast hn)]
  have w : (D n:ℝ)/n ≤ alpha r +
      (2*(1/(n:ℝ))-steep ((b:ℝ)/n)*(2*((b:ℝ)/n))*
      (η*((m:ℝ)/n)-((b:ℝ)/n)-3*(1/(n:ℝ)))) := by
    rw [div_le_iff₀ v0]
    have g' := q.trans (add_le_add le_rfl y)
    refine (le_sub_iff_add_le.mpr g').trans (le_of_eq ?_)
    unfold intensity
    field_simp
    ring
  refine w.trans_lt ?_
  rw [show alpha r - loss (alpha r) η + ε = alpha r + (-loss (alpha r) η+ε) by ring]
  exact add_lt_add_left c _

#print axioms CheckSquare.across_scales
#print axioms CheckSquare.quadratic_gap
end
end CheckSquare
