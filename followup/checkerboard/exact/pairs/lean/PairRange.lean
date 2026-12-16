import PairReflect
import PairedWidth

/-! Analytic reduction from the three moments to the parameter covered by
the finite certificate. No arithmetic on rounded endpoints is used here. -/
namespace PairTest
noncomputable section

def Ordered (e : Shape) := e.a < e.b ∧ e.b < e.c ∧ e.c < e.d
def spreadOf (e : Shape) := (e.c+e.d-e.a-e.b)/2
def Limit (τ : ℝ) := 8097/100000 < τ ∧ τ < 8098/100000 ∧ Paired.R τ = 0

variable {e : Shape} {τ : ℝ}

theorem recenter (m : Moments e) : e = bands (len e) (spreadOf e) := by
  have h : len e * ((e.a+e.b)/2) + (1-len e) * ((e.c+e.d)/2) = 1/2 := by
    unfold len
    linear_combination m.mean / 4 - (e.c+e.d)*m.mass/4
  have k : e.b-e.a=2*len e := by unfold len; ring
  have hd : e.c+e.d-e.a-e.b = 2*spreadOf e := by unfold spreadOf; ring
  have z : (e.a+e.b)/2+(1-len e)*spreadOf e = 1/2 := by
    linear_combination h - (1-len e)*hd/2
  change Ends.mk e.a e.b e.c e.d = _
  unfold bands
  congr 1 <;> linarith only [z,k,hd,m.mass]

theorem separation (h : Ordered e) : 0 ≤ spreadOf e := by
  unfold spreadOf
  linarith [h.1,h.2.1,h.2.2]

theorem equation (m : Moments e) :
    12 * len e * (1 - len e) * (spreadOf e ^ 2 - 1) = 1 := by
  have h := m.second
  rw [recenter m] at h
  simp only [bands] at h
  linear_combination 2*h

theorem enough (h : Limit τ) (m : Moments e) (k : τ ≤ len e) : ShortOK e := by
  have hp : 0 < len e := by linarith [h.1]
  refine ⟨hp,?_⟩
  intro ht
  have f : 0 ≤ Paired.R (len e) := by
    rcases eq_or_lt_of_le k with l|l
    · rw [← l,h.2.2]
    · exact h.2.2 ▸ (Paired.rise (by linarith [h.1]) ht l).le
  have v := Paired.variance (show e.b-e.a=2*len e by unfold len;ring)
    m.mass m.mean m.second
  rw [v] at f
  have u := nonneg_of_mul_nonneg_right f (show 0 < 12*len e by positivity)
  have y := abs_le_of_sq_le_sq (sub_nonneg.mp u) (by linarith)
  unfold cornerX
  linarith [(abs_le.mp y).2]

theorem short_proof (covered : Coverage) (h : Limit τ) (o : Ordered e)
    (m : Moments e) (a : τ ≤ len e) (k : len e ≤ 1/2) : Nonempty (Proof e) := by
  have av : Available (bands (len e) (spreadOf e)) := by
    apply from_tiles covered (separation o) (equation m)
    · norm_num [P]
      linarith [h.1]
    · norm_num [P]
      linarith
  rw [← recenter m] at av
  exact proof_of_available av m (enough h m a)

theorem sufficient (covered : Coverage) (h : Limit τ) (o : Ordered e)
    (m : Moments e) (a : 2*τ ≤ min (e.b-e.a) (e.d-e.c)) : Nonempty (Proof e) := by
  obtain ⟨l,r⟩ := le_min_iff.mp a
  by_cases hk : len e ≤ 1/2
  · exact short_proof covered h o m (by unfold len; linarith) hk
  have hr : Ordered (reflected e) := by
    unfold Ordered reflected
    exact ⟨sub_lt_sub_left o.2.2 _,sub_lt_sub_left o.2.1 _,sub_lt_sub_left o.1 _⟩
  unfold len at hk
  obtain ⟨p⟩ := short_proof covered h hr m.reflect
    (by simp only [len,reflected];linarith)
    (by simp only [len,reflected];linarith [m.mass])
  have q := p.mirrorProof
  rw [twice] at q
  exact ⟨q⟩

end
end PairTest
