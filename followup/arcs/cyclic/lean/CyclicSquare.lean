import CyclicCRT

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024


theorem two_labels {F I : Type*} [Field F] [Fintype I] {w : I → F × F}
    (i j : I) (l : AffLine F) (hi : intercept l.1 (w i) = l.2)
    (hj : intercept l.1 (w j) = l.2)
    (hk : ∀ k, i ≠ k → j ≠ k → intercept l.1 (w k) ≠ l.2) :
    affThrough w l = {i,j} := by
  ext k
  rw [mem_aff,mem_insert,mem_singleton]
  constructor
  · intro e
    by_contra bad
    obtain ⟨ki,kj⟩ := not_or.mp bad
    exact hk k (Ne.symm ki) (Ne.symm kj) e
  rintro (rfl|rfl) <;> assumption

variable {p : ℕ} [Fact p.Prime]

def squareGraph (f : ZMod (p*p) → ZMod (p*p)) (i : ZMod (p*p)) :
    ZMod p × ZMod p := (dropRight p p i, dropRight p p (f i))

theorem divisible {x : ZMod (p*p)} (h : dropRight p p x = 0) :
    ∃ u : ZMod (p*p), x = (p:ZMod (p*p)) * u := by
  have r := ZMod.natCast_zmod_val x
  have t : (x.val : ZMod p) = 0 := by
    rw [← map_natCast (dropRight p p) x.val,r,h]
  obtain ⟨d,e⟩ := (CharP.cast_eq_zero_iff (ZMod p) p _).mp t
  exact ⟨d,by rw [← Nat.cast_mul,← e,r]⟩

theorem square_isolates {f : ZMod (p*p) → ZMod (p*p)} (h : Avoids f) :
    Isolates (squareGraph f) (squareGraph f) := by
  intro i j ij eq
  let π := dropRight p p
  obtain ⟨u,dx⟩ := divisible (x:=j-i) (by
    rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.fst eq.symm))
  obtain ⟨v,dy⟩ := divisible (x:=f j-f i) (by
    rw [map_sub]; exact sub_eq_zero.mpr (congrArg Prod.snd eq.symm))
  have un : π u ≠ 0 := fun e => ij (sub_eq_zero.mp (dx.trans ((kill_iff u).mpr e))).symm
  let m := π v / π u
  have mu : m * π u = π v := div_mul_cancel₀ _ un
  let d := some m
  let l : AffLine (ZMod p) := (d,intercept d (squareGraph f i))
  refine ⟨l,?_⟩
  refine two_labels i j l rfl ?_ ?_
  · change intercept d (squareGraph f j) = intercept d (squareGraph f i)
    rw [eq]
  · intro k ik jk e
    apply h i j k ij ik jk
    change (j-i)*(f k-f i) - (f j-f i)*(k-i) = 0
    rw [dx,dy,mul_assoc,mul_assoc,← mul_sub,kill_iff]
    simp only [map_sub,map_mul]
    change π u*(π (f k)-π (f i))-π v*(π k-π i) = 0
    change π (f k)-m*π k = π (f i)-m*π i at e
    rw [← mu]
    linear_combination π u * e


theorem no_square_aux (p5 : 5 ≤ p)
    (prime : ∀ g : ZMod p → ZMod p, Avoids g → Function.Injective g → False) :
    ¬ ExistsGraph (p*p) := by
  rintro ⟨f,h⟩
  have b := isolation_bound (square_isolates h) (p:ℤ)
    (by rw [ZMod.card,ZMod.card];push_cast;rfl)
  rw [ZMod.card] at b
  have n := coll_nonneg (squareGraph f)
  have z : collisions (squareGraph f) = 0 := by
    by_contra c
    have a := mul_pos (gain_pos (p:ℤ) (by omega)) (lt_of_le_of_ne n (Ne.symm c))
    linarith
  have inj := inj_of_coll_zero z
  apply prime _ (descend h)
  intro i j e
  apply widen_inj (s:=p)
  apply inj
  refine Prod.ext ?_ e
  change dropRight p p (widen p i) = dropRight p p (widen p j)
  simp only [widen,map_mul,map_natCast,CharP.cast_eq_zero (ZMod p) p,zero_mul]

end CyclicTriples
