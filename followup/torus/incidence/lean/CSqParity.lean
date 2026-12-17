import CSqPairs
/-! Compression of a set of one checkerboard colour to a rectangular subgroup. -/
namespace TorusCount
open TorusSix TorusPower Finset
noncomputable section
open scoped Classical
variable {p a b i j k d h n m : ℕ} {P Q R : Pt} {S : Board}

def pack (e : ℤ) (P : Pt) : Pt := (P.1,(P.2-P.1-e)/2)
def unpack (e : ℤ) (P : Pt) : Pt := (P.1,e + P.1 + 2*P.2)

def Mono (S : Board) (e : ℤ) : Prop := ∀ P ∈ S, (P.1+P.2)%2=e

variable {e : ℤ}

lemma recover (he : Mono S e) (hp : P ∈ S) : unpack e (pack e P) = P := by
  exact Prod.ext rfl (by have := he P hp; simp only [unpack,pack]; omega)

lemma unpack_inj (e : ℤ) : Function.Injective (unpack e) := by
  intro u v h
  have hx := congrArg Prod.fst h
  change u.1 = v.1 at hx
  have hy : e+u.1+2*u.2=e+v.1+2*v.2 := congrArg Prod.snd h
  exact Prod.ext hx (by omega)

lemma pack_count (he : Mono S e) : (S.image (pack e)).card = S.card := by
  apply card_image_of_injOn
  intro P hp Q hq h
  exact (recover he hp).symm.trans ((congrArg (unpack e) h).trans (recover he hq))

lemma unpack_step {M x y : ℤ} (h : On (2*M) M P x y Q) (e : ℤ) :
    On (2*M) (2*M) (unpack e P) x (x+2*y) (unpack e Q) := by
  obtain ⟨t,u,v⟩ := h
  refine ⟨t,u,?_⟩
  change (x+2*y)*t ≡ e+Q.1+2*Q.2-(e+P.1+2*P.2) [ZMOD 2*M]
  convert u.add (Int.ModEq.mul_left' (c:=2) v) using 1 <;> ring

lemma unpack_line {M : ℤ} (h : Collinear (2*M) M P Q R) (e : ℤ) :
    Collinear (2*M) (2*M) (unpack e P) (unpack e Q) (unpack e R) := by
  obtain ⟨x,y,hq,hr⟩ := line_iff.mpr h
  exact line_iff.mp ⟨_,_,unpack_step hq e,unpack_step hr e⟩

lemma unpack_member (he : Mono S e) (u : P ∈ S.image (pack e)) :
    unpack e P ∈ S := by
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp u
  rwa [recover he hQ]

lemma fewer (he : Mono S e) (n : ℕ) :
    (bad (2*n) n (S.image (pack e))).card ≤ (bad (2*n) (2*n) S).card := by
  apply card_le_card_of_injOn (fun t : Pair => (unpack e t.1,unpack e t.2))
  · intro t ht
    obtain ⟨a,b,R,hR,h1,h2,h3⟩ := mem_filter.mp ht
    obtain ⟨x,y⟩ := mem_product.mp a
    simp only [Nat.cast_mul,Nat.cast_ofNat] at h3
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨unpack_member he x,unpack_member he y⟩,
      (fun u => b (unpack_inj e u)),unpack e R,unpack_member he hR,(fun u => h1 (unpack_inj e u)),
      (fun u => h2 (unpack_inj e u)),?_⟩
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using unpack_line h3 e
  · intro t _ s _ h
    exact Prod.ext (unpack_inj e (congrArg Prod.fst h)) (unpack_inj e (congrArg Prod.snd h))

end
end TorusCount
