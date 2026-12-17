import CSqLevels
import CSqEnergy
/-! Averaging after refining just the second coordinate. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

lemma energy_step (S : Board) (hp : p.Prime) (n : ℕ) :
    energy S (residue (n*p) n) ≤ p * energy S (residue (n*p) (n*p)) := by
  apply energy_finer
  · intro P Q h
    rw [res_eq,Nat.cast_mul] at h ⊢
    exact ⟨h.1,dvd_trans (dvd_mul_right _ _) h.2⟩
  intro u
  let f (s : ℤ) : Pt := (u.1,(u.2+(n:ℤ)*s)%((n:ℤ)*p))
  have sub : (fiber S (residue (n*p) n) u).image (residue (n*p) (n*p)) ⊆
      (box p 1).image f := by
    intro v hv
    obtain ⟨P,hP,rfl⟩ := mem_image.mp hv
    have e := (mem_filter.mp hP).2
    have e1 : P.1 % ((n*p:ℕ):ℤ) = u.1 := congrArg Prod.fst e
    have e2 : P.2 % (n:ℤ) = u.2 := congrArg Prod.snd e
    obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp
      (show u.2 ≡ P.2 [ZMOD (n:ℤ)] from e2 ▸ zmod _ _)
    refine mem_image.mpr ⟨w % (p:ℤ),by simpa [z] using home hp w 1,?_⟩
    refine Prod.ext e1.symm ?_
    simp only [f,residue,Nat.cast_mul]
    change u.2+n*(w%p) ≡ P.2 [ZMOD (n:ℤ)*p]
    rw [show P.2 = u.2+n*w by omega]
    exact Int.ModEq.add (Int.ModEq.refl _) (Int.ModEq.mul_left' (zmod _ _))
  exact (card_le_card sub).trans (card_image_le.trans (by rw [count_box,pow_one]))

def counted (w : Pair → ℝ) (S : Board) (d : ℕ) : ℝ :=
  ∑ e ∈ agreeSet (S ×ˢ S) d, w e

lemma actual (cop : d.Coprime p) (S : Board) (j : ℕ) :
    counted (pointWt p j) S d =
    (p:ℝ)^j*energy S (residue (d*p^j) (d*p^j)) := by
  have h := cop.pow_right j
  unfold counted pointWt
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,square_eq]
  have he : {e ∈ agreeSet (S ×ˢ S) d | Agree (p^j) e.1 e.2} =
      agreeSet (S ×ˢ S) (d*p^j) := by
    ext e
    simp only [agreeSet,mem_filter,agree_prod h dvd_rfl dvd_rfl,and_assoc]
  rw [he]

lemma further (cop : d.Coprime p) (S : Board) (j : ℕ) :
    counted (extraWt p j) S d =
    (p:ℝ)^j*energy S (residue (d*p^(j+1)) (d*p^j)) := by
  have h : IsCoprime (d:ℤ) (z p j) := by
    simpa only [Nat.cast_pow] using Nat.isCoprime_iff_coprime.mpr (cop.pow_right j)
  have h1 : IsCoprime (d:ℤ) (z p (j+1)) := by
    simpa only [Nat.cast_pow] using Nat.isCoprime_iff_coprime.mpr (cop.pow_right (j+1))
  have he : {e ∈ agreeSet (S ×ˢ S) d | moreX p j e} =
      eqpairs S (residue (d*p^(j+1)) (d*p^j)) := by
    ext e
    simp only [agreeSet,mem_filter,eqpairs,moreX,res_eq,Agree,Nat.cast_mul,Nat.cast_pow]
    constructor
    · rintro ⟨⟨a,b,c⟩,x,y⟩
      exact ⟨a,h1.mul_dvd b x,h.mul_dvd c y⟩
    · rintro ⟨a,b,c⟩
      exact ⟨⟨a,dvd_trans (dvd_mul_right _ _) b,dvd_trans (dvd_mul_right _ _) c⟩,
        dvd_trans (dvd_mul_left _ _) b,dvd_trans (dvd_mul_left _ _) c⟩
  unfold counted extraWt energy
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,he]

lemma ineq_step (cop : d.Coprime p) (hp : p.Prime) (S : Board) (j : ℕ) :
    counted (extraWt p j) S d ≤ counted (pointWt p (j+1)) S d := by
  rw [further cop,actual cop,pow_succ,pow_succ,mul_assoc ((p:ℝ)^j),← mul_assoc d]
  exact mul_le_mul_of_nonneg_left (energy_step S hp _) (by positivity)

lemma starting (S : Board) (p d : ℕ) :
    counted (pointWt p 0) S d = energy S (residue d d) := by
  rw [square_eq]
  simp [counted,pointWt,Agree]

lemma telescope (cop : d.Coprime p) (hp : p.Prime) (S : Board) (j : ℕ) :
    energy S (residue d d) ≤ counted (used p j) S d + counted (pointWt p j) S d := by
  induction j with
  | zero => rw [starting]; simp [counted,used]
  | succ i ih =>
    have he : counted (used p (i+1)) S d =
        counted (used p i) S d + counted (pointWt p i) S d - counted (extraWt p i) S d := by
      simp only [counted,used,sum_range_succ,sum_add_distrib,sum_sub_distrib]
      ring
    rw [he]
    exact ih.trans (by linarith only [ineq_step cop hp S i])

end
end TorusCount
