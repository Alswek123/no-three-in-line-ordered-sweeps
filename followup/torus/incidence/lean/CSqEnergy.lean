import CSqPairs
/-! The energy of a partition and of a bounded refinement. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

def agreeSet (G : Pairs) (d : ℕ) := G.filter (fun t => Agree d t.1 t.2)

def fiber (S : Board) (f : Pt → Pt) (u : Pt) : Board := S.filter fun P => f P = u

def eqpairs (S : Board) (f : Pt → Pt) : Pairs := (S ×ˢ S).filter fun e => f e.1 = f e.2

def energy (S : Board) (f : Pt → Pt) : ℝ := (eqpairs S f).card

variable {f g : Pt → Pt} {U V : Board}

lemma energy_sum (hf : Set.MapsTo f (S:Set Pt) ↑U) :
    energy S f = ∑ u ∈ U, ((fiber S f u).card:ℝ)^2 := by
  have cu : Set.MapsTo (fun e : Pair => f e.1) ↑(eqpairs S f) ↑U := by
    intro e he
    exact hf (mem_product.mp (mem_filter.mp he).1).1
  unfold energy
  rw [card_eq_sum_card_fiberwise cu,Nat.cast_sum]
  apply sum_congr rfl
  intro u _
  have he : (eqpairs S f).filter (fun e => f e.1 = u) = fiber S f u ×ˢ fiber S f u := by
    ext ⟨P,Q⟩
    simp only [eqpairs,mem_filter,mem_product,fiber]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,he⟩,rfl⟩
      exact ⟨⟨h1,rfl⟩,h2,he.symm⟩
    · rintro ⟨⟨h1,rfl⟩,h2,he⟩
      exact ⟨⟨⟨h1,h2⟩,he.symm⟩,rfl⟩
  rw [he,card_product,Nat.cast_mul,sq]

lemma energy_lower (hf : Set.MapsTo f (S:Set Pt) ↑U) :
    (S.card:ℝ)^2 ≤ U.card * energy S f := by
  have h := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) (fun u => ((fiber S f u).card:ℝ))
  have he : ∑ u ∈ U, ((fiber S f u).card:ℝ) = S.card := by
    exact_mod_cast (card_eq_sum_card_fiberwise hf).symm
  simp only [one_mul,he,one_pow,sum_const,nsmul_eq_mul,mul_one] at h
  rwa [energy_sum hf]

lemma to_image (S : Board) (f : Pt → Pt) : Set.MapsTo f (S:Set Pt) ↑(S.image f) :=
  fun _ h => mem_image_of_mem _ h

lemma energy_finer (S : Board) (f g : Pt → Pt) (p : ℕ)
    (refine : ∀ P Q, g P = g Q → f P = f Q)
    (two : ∀ u, ((fiber S f u).image g).card ≤ p) :
    energy S f ≤ p * energy S g := by
  have cu : Set.MapsTo (fun e : Pair => f e.1) ↑(eqpairs S g) ↑(S.image f) := by
    intro e he
    exact to_image S f (mem_product.mp (mem_filter.mp he).1).1
  rw [energy_sum (to_image S f)]
  unfold energy
  rw [card_eq_sum_card_fiberwise cu,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro u _
  have he : (eqpairs S g).filter (fun e => f e.1 = u) = eqpairs (fiber S f u) g := by
    ext ⟨P,Q⟩
    simp only [eqpairs,mem_filter,mem_product,fiber]
    have hh := refine P Q
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,he⟩,rfl⟩
      exact ⟨⟨⟨h1,rfl⟩,h2,(hh he).symm⟩,he⟩
    · rintro ⟨⟨⟨h1,rfl⟩,h2,_⟩,he⟩
      exact ⟨⟨⟨h1,h2⟩,he⟩,rfl⟩
  rw [he]
  exact (energy_lower (to_image (fiber S f u) g)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast two u) (Nat.cast_nonneg _))

def residue (m n : ℕ) (P : Pt) : Pt := (P.1%(m:ℤ),P.2%(n:ℤ))

lemma res_eq : residue m n P = residue m n Q ↔
    (m:ℤ) ∣ Q.1-P.1 ∧ (n:ℤ) ∣ Q.2-P.2 := by
  rw [Prod.ext_iff,← Int.modEq_iff_dvd,← Int.modEq_iff_dvd]
  rfl

lemma square_eq (S : Board) (d : ℕ) :
    energy S (residue d d) = (agreeSet (S ×ˢ S) d).card := by
  unfold energy eqpairs agreeSet
  congr 2
  ext e
  simp only [mem_filter,res_eq,Agree]

lemma square_lower (S : Board) (hd : 0 < d) :
    ((S.card:ℝ)/d)^2 ≤ energy S (residue d d) := by
  let I := Ico (0:ℤ) d
  have h : Set.MapsTo (residue d d) ↑S ↑(I ×ˢ I) := by
    have hd' : 0 < (d:ℤ) := by exact_mod_cast hd
    intro P _
    exact mem_product.mpr ⟨mem_Ico.mpr ⟨Int.emod_nonneg _ hd'.ne',Int.emod_lt_of_pos _ hd'⟩,
      mem_Ico.mpr ⟨Int.emod_nonneg _ hd'.ne',Int.emod_lt_of_pos _ hd'⟩⟩
  have hu := energy_lower h
  have hi : I.card = d := by simp [I]
  rw [card_product,hi,Nat.cast_mul,← sq,mul_comm] at hu
  rwa [div_pow,div_le_iff₀ (by positivity : (0:ℝ) < (d:ℝ)^2)]

end
end TorusCount
