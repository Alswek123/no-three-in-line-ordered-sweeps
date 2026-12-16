import ContactFit

namespace ContactBoard
open Board Board.Profile Board.Grid Prellberg Prellberg.Conic CheckSquare
noncomputable section
open scoped Classical

private lemma sameL {x y b w : ℝ} (h : |x-y| ≤ w) (a : y ≤ b)
    (f : ¬ |y-b| ≤ w) : x ≤ b := by
  have hp := (abs_nonneg _).trans h
  by_contra! c
  exact f (abs_le.mpr ⟨by linarith [(abs_le.mp h).2],by linarith [(abs_le.mp h).1]⟩)

private lemma sameR {x y b w : ℝ} (h : |x-y| ≤ w) (a : b ≤ y)
    (f : ¬ |y-b| ≤ w) : b ≤ x := by
  have hp := (abs_nonneg _).trans h
  by_contra! c
  exact f (abs_le.mpr ⟨by linarith [(abs_le.mp h).2],by linarith [(abs_le.mp h).1]⟩)

theorem move_core (u : Profile) {x z a b w : ℝ}
    (hx : x ≤ z) (hz : z ≤ 1) (hs : 1 ≤ x+z) (c : u.Locus a b)
    (h : |a-x|+|b-z| ≤ w) : u.Locus x z ∨ near u w a b := by
  by_cases h0 : near u w a b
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
  · exact .inl ⟨sameR tx l cx,sameL tz r dz,sameR tu e es,sameL tu f fs⟩
  refine .inr ⟨sameR tx i p,sameL tx j cx,sameR tz k dz,?_,sameR tv v fd,sameL tv g gd⟩
  exact t.imp (fun m => sameL tu m es) (fun m => sameR tu m fs)


variable {m n : ℕ} {r : Root} {u : Profile} {q : Point}

theorem mask_mem (f : Fit (alpha r) m n)
    (h : q ∈ octagon m ⌊(2*m:ℝ)/alpha r⌋₊)
    (c : core u n (2/(m:ℝ)) (embed m n q)) :
    q ∈ mask u (alpha r) m := by
  refine Finset.mem_filter.mpr ⟨h,?_⟩
  have a := diamond_bound (alpha_pos r) f.width h
  obtain ⟨t,v,y⟩ := fold_diamond a
  have d := embed_sub f.room f.odd h
  have e : (1-(m:ℤ))%2=0 ∨ (1-(m:ℤ))%2=1 := by omega
  rw [cells_eq n e] at d
  have k := point_inside f.side (e:=((1-(m:ℤ))%2)) ⟨embed m n q,d⟩
  change |R n (embed m n q)|+|V n (embed m n q)| ≤ 1 at k
  have eq : R n (embed m n q)=(2*(q.1:ℝ)+1-m)/n ∧
      V n (embed m n q)=(2*(q.2:ℝ)+1-m)/n := by
    unfold R V
    rw [(embed_eq f.odd m q).1,(embed_eq f.odd m q).2]
    push_cast
    exact ⟨rfl,rfl⟩
  have b : |R n (embed m n q)| ≤ 1 := by linarith only [k,abs_nonneg (V n (embed m n q))]
  have b' : |V n (embed m n q)| ≤ 1 := by linarith only [k,abs_nonneg (R n (embed m n q))]
  have l : |atCell (alpha r) m q.1-R n (embed m n q)| ≤ 1/(m:ℝ) := by
    rw [eq.1] at b ⊢
    exact scaled_diff f _ b
  have l' : |atCell (alpha r) m q.2-V n (embed m n q)| ≤ 1/(m:ℝ) := by
    rw [eq.2] at b' ⊢
    exact scaled_diff f _ b'
  have g := sorted_diff l l'
  rw [show 2*(1/(m:ℝ))=2/(m:ℝ) by ring] at g
  exact (move_core u t v y c.1 g).resolve_right (fun z => c.2 (near_edges u _ z))

end
end ContactBoard
