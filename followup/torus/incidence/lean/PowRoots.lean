import PowBasic
/-! Representatives of the roots of one linear congruence. -/

namespace TorusPower
open TorusSix Finset
variable {p a b d k j m : ℕ} {P Q R : Pt} {S T : Board}


def mult (p m : ℕ) : Finset ℤ :=
  (box p m).filter (fun x => (p:ℤ) ∣ x)

def units (p m : ℕ) : Finset ℤ := box p m \ mult p m

lemma mult_sub (p m : ℕ) : mult p m ⊆ box p m := filter_subset _ _

lemma count_mult (hp : p.Prime) (ha : 0 < a) :
    (mult p a).card = p^(a-1) := by
  have hp' : 0 < (p:ℤ) := Int.ofNat_pos.mpr hp.pos
  have e : z p a = p*z p (a-1) := by
    simpa [z] using (zsub p (show 1 ≤ a from ha)).symm
  have hm : mult p a = (box p (a-1)).image (fun i => (p:ℤ)*i) := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,i,rfl⟩ := mem_filter.mp h
      rw [box,mem_Ico,e] at hx
      exact mem_image.mpr ⟨i,mem_Ico.mpr ⟨nonneg_of_mul_nonneg_right hx.1 hp',
        lt_of_mul_lt_mul_left hx.2 hp'.le⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      obtain ⟨hi,hj⟩ := mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨mul_nonneg hp'.le hi,
        by rw [e]; exact mul_lt_mul_of_pos_left hj hp'⟩,dvd_mul_right _ _⟩
  rw [hm,card_image_of_injOn (fun _ _ _ _ h => mul_left_cancel₀ hp'.ne' h),count_box]

@[simp] lemma mem_units {t : ℤ} :
    t ∈ units p a ↔ t ∈ box p a ∧ ¬ (p:ℤ) ∣ t := by
  simp only [units,mult,mem_sdiff,mem_filter]
  exact ⟨fun h => ⟨h.1,fun u => h.2 ⟨h.1,u⟩⟩,fun h => ⟨h.1,fun u => h.2 u.2⟩⟩

lemma count_units (hp : p.Prime) (ha : 0 < a) :
    (units p a).card = (p-1)*p^(a-1) := by
  have e := card_sdiff_add_card_eq_card (mult_sub p a)
  rw [count_mult hp ha,count_box] at e
  rw [units,Nat.sub_mul,one_mul,← pow_succ',Nat.sub_add_cancel ha]
  omega


lemma many_roots (hp : p.Prime) (hj : j < a) {x y : ℤ} (hx : ¬ (p:ℤ) ∣ x) :
    ∃ W : Finset ℤ, W.card = p^j ∧
      ∀ t ∈ W, t ∈ box p a ∧ t*x ≡ y [ZMOD z p (a-j)] ∧
        ((p:ℤ) ∣ t ↔ (p:ℤ) ∣ y) := by
  obtain ⟨t,ht,e⟩ := invert hp hx (a-j) y
  obtain ⟨ht1,ht2⟩ := mem_Ico.mp ht
  let f (i : ℤ) := t + z p (a-j) * i
  have hm := pos hp (a-j)
  have hi : Function.Injective f := fun _ _ he =>
    mul_left_cancel₀ hm.ne' (add_left_cancel he)
  refine ⟨(box p j).image f,by rw [card_image_of_injective _ hi,count_box],?_⟩
  intro s hs
  obtain ⟨i,hj',rfl⟩ := mem_image.mp hs
  obtain ⟨h1,h2⟩ := mem_Ico.mp hj'
  have eq : f i ≡ t [ZMOD z p (a-j)] := by
    refine Int.modEq_iff_dvd.mpr ⟨-i,?_⟩
    unfold f; ring
  have ef := (eq.mul (Int.ModEq.refl x)).trans e
  refine ⟨mem_Ico.mpr ⟨add_nonneg ht1 (mul_nonneg hm.le h1),?_⟩,ef,?_⟩
  · have h3 : i+1 ≤ z p j := by omega
    have h4 := mul_le_mul_of_nonneg_left h3 hm.le
    rw [mul_add,mul_one,mul_comm (z p (a-j)) (z p j),zsub p hj.le] at h4
    unfold f
    omega
  · have hh := left_dvd ef (p_dvd p (show 0 < a-j by omega))
    have cp : IsCoprime (p:ℤ) x := by simpa [z] using absunit hp hx 1
    exact ⟨fun ha => hh.mp (dvd_mul_of_dvd_left ha _),fun ha =>
      cp.dvd_of_dvd_mul_left (by rw [mul_comm]; exact hh.mpr ha)⟩

end TorusPower
