import Diamond

namespace ContactBoard
open Board Board.Profile
noncomputable section

def close (v p c d w : ℝ) := |v-p| ≤ w ∨ |v-c| ≤ w ∨ |v-d| ≤ w
def nearD (u : Profile) (w x : ℝ) := close x u.p u.c u.d w
def nearA (u : Profile) (w x : ℝ) := close x u.e u.f u.g w
def near (u : Profile) (w x z : ℝ) :=
  nearD u w x ∨ nearD u w z ∨ nearA u w (x+z-1) ∨ nearA u w (1+x-z)

private lemma stayL {x y b w : ℝ} (h : |x-y| ≤ w) (a : y ≤ b)
    (f : ¬ |x-b| ≤ w) : x ≤ b := by
  have hp := (abs_nonneg _).trans h
  by_contra! c
  exact f (abs_le.mpr ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩)

private lemma stayR {x y b w : ℝ} (h : |x-y| ≤ w) (a : b ≤ y)
    (f : ¬ |x-b| ≤ w) : b ≤ x := by
  have hp := (abs_nonneg _).trans h
  by_contra! c
  exact f (abs_le.mpr ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩)

theorem cross (u : Profile) {x z a b w : ℝ}
    (hx : x ≤ z) (hz : z ≤ 1) (hs : 1 ≤ x+z) (c : u.Locus a b)
    (h : |a-x|+|b-z| ≤ w) : u.Locus x z ∨ near u w x z := by
  by_cases h0 : near u w x z
  · exact .inr h0
  left
  unfold near nearD nearA close at h0
  simp only [not_or] at h0
  obtain ⟨⟨p,cx,dx⟩,⟨_,cz,dz⟩,⟨es,fs,_⟩,⟨_,fd,gd⟩⟩ := h0
  rw [abs_sub_comm a x,abs_sub_comm b z] at h
  have u1 := abs_nonneg (x-a)
  have u2 := abs_nonneg (z-b)
  have tx : |x-a| ≤ w := by linarith only [h,u2]
  have tz : |z-b| ≤ w := by linarith only [h,u1]
  have tu : |x+z-1-(a+b-1)| ≤ w := by
    rw [show x+z-1-(a+b-1)=(x-a)+(z-b) by ring]
    exact (abs_add_le _ _).trans h
  have tv : |1+x-z-(1+a-b)| ≤ w := by
    rw [show 1+x-z-(1+a-b)=(x-a)-(z-b) by ring]
    exact (abs_sub _ _).trans h
  refine ⟨hx,hz,hs,?_⟩
  rcases c.2.2.2 with ⟨l,r,e,f⟩|⟨i,j,k,t,v,g⟩
  · exact .inl ⟨stayR tx l cx,stayL tz r dz,stayR tu e es,stayL tu f fs⟩
  refine .inr ⟨stayR tx i p,stayL tx j cx,stayR tz k dz,?_,stayR tv v fd,stayL tv g gd⟩
  exact t.imp (fun m => stayL tu m es) (fun m => stayR tu m fs)

theorem small_bill {u : Profile} {r : Root} (hu : u.Exact r) (x z w : ℝ)
    (hx : x ≤ z) (hz : z ≤ 1) (hs : 1 ≤ x+z)
    (h : u.total x z/u.target ≤ 1+w/1000) :
    u.Locus x z ∨ near u w x z := by
  have p : u.target ≤ u.total x z := u.cover hu.bal x z hx hz
  have pv : 1 ≤ u.total x z/u.target := (le_div_iff₀ u.posTarget).mpr (by simpa using p)
  have w0 : 0 ≤ w := by linarith only [h,pv]
  have k := (div_le_iff₀ u.posTarget).mp h
  have m := mul_le_mul_of_nonneg_left (u.target_bound hu.bal hu.tight) w0
  obtain ⟨a,b,c,d⟩ := u.close_to_contact hu.bal hu.tight x z (w/1200) hx hz hs
    (by linarith only [k,m])
  exact cross u hx hz hs c (by linarith only [d])

end
end ContactBoard
