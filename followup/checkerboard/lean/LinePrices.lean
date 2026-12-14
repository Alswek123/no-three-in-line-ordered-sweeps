import Integral

/-! Signed point targets from finite lists of nonnegative line prices. -/
namespace Prellberg.Cert
open Conic
noncomputable section

abbrev Rates := List (ℤ × ℕ)
def get : Rates → ℤ → ℕ
  | [], _ => 0
  | (i,c)::l, t => if t=i then c else get l t

def amount : Rates → ℕ
  | [] => 0
  | (_,c)::l => c+amount l

structure Sheet where
  rows : Rates
  cols : Rates
  sums : Rates
  diffs : Rates

def Sheet.pay (L : Sheet) (p : Point) :=
  get L.rows p.1+get L.cols p.2+get L.sums (p.1+p.2)+get L.diffs (p.1-p.2)

def Sheet.cost (L : Sheet) := 2*(amount L.rows+amount L.cols+amount L.sums+amount L.diffs)

theorem single {S : Finset Point} {w : Point → ℝ} (pos : ∀ p ∈ S, 0 ≤ w p)
    (f : Point → ℤ) (h : ∀ k : ℤ, (∑ p ∈ S, if f p=k then w p else 0) ≤ 2)
    (l : Rates) :
    (∑ p ∈ S, (get l (f p):ℝ)*w p) ≤ 2*amount l := by
  induction l with
  | nil => simp [get,amount]
  | cons q l ih =>
    obtain ⟨k,c⟩ := q
    have t : (∑ p ∈ S, (get ((k,c)::l) (f p):ℝ)*w p) ≤
        ∑ p ∈ S, (c*(if f p=k then w p else 0)+(get l (f p):ℝ)*w p) := by
      apply Finset.sum_le_sum
      intro p hp
      by_cases b : f p=k
      · simpa [get,b] using mul_nonneg (Nat.cast_nonneg (α:=ℝ) (get l k)) (pos p hp)
      simp [get,b]
    rw [Finset.sum_add_distrib,← Finset.mul_sum] at t
    rw [amount,Nat.cast_add]
    linarith only [t,ih,mul_le_mul_of_nonneg_left (h k) (Nat.cast_nonneg (α:=ℝ) c)]

theorem Sheet.bound {n : ℕ} {e : ℤ} {w : Point → ℝ}
    (hw : feasible n e w) (L : Sheet) :
    (∑ p ∈ cells n e, (L.pay p:ℝ)*w p) ≤ L.cost := by
  obtain ⟨pos,h₁,h₂,h₃,h₄⟩ := hw
  unfold pay cost
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_mul,Finset.sum_add_distrib]
  linarith only [single pos Prod.fst h₁ L.rows,single pos Prod.snd h₂ L.cols,
    single pos (fun p => p.1+p.2) h₃ L.sums,single pos (fun p => p.1-p.2) h₄ L.diffs]

theorem check_sites (n : ℕ) (e : ℤ) (P : Point → Prop)
    (h : ∀ i ∈ List.range n, ∀ j ∈ List.range n, ((i:ℤ)+j)%2=e → P (i,j)) :
    ∀ p ∈ cells n e, P p := by
  rintro ⟨x,y⟩ m
  simp only [cells,Finset.mem_filter,Finset.mem_product,Finset.mem_Ico] at m
  have a : (x.toNat:ℤ)=x := by omega
  have b : (y.toNat:ℤ)=y := by omega
  have t := h x.toNat (List.mem_range.mpr (by omega)) y.toNat
    (List.mem_range.mpr (by omega)) (by omega)
  simpa only [a,b] using t

theorem split {n : ℕ} {e : ℤ} {w : Point → ℝ} (hw : feasible n e w)
    (a b : Sheet) (f : Point → ℕ) (m d p q : ℕ)
    (integer : ∃ h : ℕ, (∑ t ∈ cells n e, (f t:ℝ)*w t)=h)
    (low : ∀ t ∈ cells n e, m ≤ a.pay t+p*f t)
    (high : ∀ t ∈ cells n e, d+q*f t ≤ b.pay t)
    (c : ℕ) (cl : a.cost < m*c) (ch : b.cost < d*c+q) :
    (∑ t ∈ cells n e, w t) < c := by
  obtain ⟨h,hh⟩ := integer
  by_contra! hmass
  by_cases hz : h=0
  · have l : (∑ t ∈ cells n e, (m:ℝ)*w t) ≤
        ∑ t ∈ cells n e, ((a.pay t:ℝ)*w t+p*((f t:ℝ)*w t)) := by
      apply Finset.sum_le_sum
      intro t ht
      rw [← mul_assoc,← add_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast low t ht) (hw.1 t ht)
    rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,hh,hz,Nat.cast_zero,mul_zero,add_zero] at l
    have t := (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α:=ℝ) m)).trans
      (l.trans (a.bound hw))
    exact (not_le_of_gt (by exact_mod_cast cl : (a.cost:ℝ) < m*(c:ℝ))) t
  have l : (∑ t ∈ cells n e, ((d:ℝ)*w t+q*((f t:ℝ)*w t))) ≤
      ∑ t ∈ cells n e, (b.pay t:ℝ)*w t := by
    apply Finset.sum_le_sum
    intro t ht
    rw [← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast high t ht) (hw.1 t ht)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hh] at l
  have hq := mul_le_mul_of_nonneg_left
    (show (1:ℝ) ≤ h by exact_mod_cast (show 1 ≤ h by omega)) (Nat.cast_nonneg (α:=ℝ) q)
  have high' : (b.cost:ℝ) < (d:ℝ)*c+q := by exact_mod_cast ch
  linarith only [l.trans (b.bound hw),hq,high',
    mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg (α:=ℝ) d)]

end
end Prellberg.Cert
