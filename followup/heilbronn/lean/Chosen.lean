import Sweep
import GeoScore

namespace Heil.Board
open Finset Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {n : ℕ} {i j k v w : Site n} {c : Board n} {z : c.Final}

lemma earlier (ij : Before i j) (s : Book (Site n)) (f : c.scan.first s j) : i ∈ s.used := by
  by_contra h
  exact not_le.mpr (before_index.mp ij) (f.2 _ h)

lemma ne_of_before (ij : Before i j) : i ≠ j := fun e =>
  (before_index.mp ij).ne (congrArg index e)

lemma spaced (ij : Before i j) (xi : z.val.hit i) (xj : z.val.hit j) :
    c.B*c.R < dist i j := by
  obtain ⟨s,_,f,pre,h,_,g,_⟩ := z.property.1.origin j (all z j)
  have seen := earlier ij s f
  have y := g xj
  rw [h] at y
  exact lt_of_not_ge fun l => Plan.live y (Or.inr (Or.inl
    ⟨i,seen,(pre.hit _ seen).symm.trans xi,ne_of_before ij,l⟩))

lemma blocked (ij : Before i j) (xi : z.val.hit i) (xj : z.val.hit j)
    (w : ∀ s, c.scan.first s i → Plan.Prefix s z.val → c.watch s.hit i j) : False := by
  have h := z.property.1.picked xj
  obtain ⟨s,hs,f,pr,e,small⟩ := z.property.1.frozen j h.2.2 i (all z i)
  have future : j ∉ s.used := fun hj =>
    not_le.mpr (before_index.mp ij) (hs.prior _ hj i f.1).le
  have g : z.val.aim i j := by
    rw [e]
    exact ⟨future,(ne_of_before ij).symm,small,w s f pr⟩
  exact h.2.1.ne' (z.property.1.killed (all z i) xi g)

lemma large_step (ij : Before i j) (xi : z.val.hit i) (xj : z.val.hit j)
    (pos : 0 < (area i j k).natAbs) (small : (area i j k).natAbs ≤ c.B) :
    c.R < height i j := by
  by_contra! le
  apply not_le.mpr (spaced ij xi xj)
  exact (dist_le_height_mul pos small).trans (by rw [Nat.mul_comm c.B]; exact Nat.mul_le_mul_right _ le)

lemma no_pair (ij : Before i j) (xi : z.val.hit i) (xj : z.val.hit j) :
    ¬ share c.H i j := fun h => blocked ij xi xj fun _ _ _ => Or.inl h

lemma triple (hr : c.H ≤ c.R) (ij : Before i j) (jk : Before j k)
    (xi : z.val.hit i) (xj : z.val.hit j) (xk : z.val.hit k) :
    c.B < (area i j k).natAbs := by
  by_contra! small
  have ik := before_index.mpr ((before_index.mp ij).trans (before_index.mp jk))
  have di := ne_of_before ij
  have dj := ne_of_before jk
  have dk := ne_of_before ik
  have rot : area j k i = area i j k := by unfold area; ring
  have rev : area i k j = -area i j k := by unfold area; ring
  have flip : area j i k = -area i j k := by unfold area; ring
  apply blocked jk xj xk
  intro s f pr
  right
  have saved : s.hit i := (pr.hit i (earlier ij s f)).symm.trans xi
  by_cases col : area i j k = 0
  · have e : k ∈ line i j := geo_mem_line.mpr col
    have tall : c.H < height i j := by
      by_contra! lo
      rcases share_three di dk dj e lo with a|a|a
      · exact no_pair ij xi xj a
      · exact no_pair ik xi xk a
      · exact no_pair jk xj xk a
    have e' : k ∈ line j i := by rw [geo_line_comm]; exact e
    refine ⟨?_,i,mem_filter.mpr ⟨mem_univ _,di,dk,?_,Or.inl ?_⟩,saved⟩
    · rw [geo_height_comm k j,← geo_height_eq di.symm dj e',geo_height_comm j i]
      exact tall
    · simp [flip,col]
    · simp [flip,col]
  · have pos := Int.natAbs_pos.mpr col
    have a := large_step ij xi xj pos small
    have b := large_step (k:=i) jk xj xk (by rwa [rot]) (by rwa [rot])
    have g := large_step (k:=j) ik xi xk (by simpa [rev] using pos) (by simpa [rev] using small)
    rw [geo_height_comm i j] at a
    refine ⟨by rw [geo_height_comm]; exact hr.trans_lt b,
      i,mem_filter.mpr ⟨mem_univ _,di,dk,by simpa [flip] using small, Or.inr ?_⟩,saved⟩
    rw [geo_height_comm k j,geo_height_comm k i]
    exact ⟨b,g,a⟩

theorem safe (z : c.Final) (hr : c.H ≤ c.R) :
    Safe c.B (univ.filter fun i => z.val.hit i) := by
  apply safe_of_before
  intro i hi j hj k hk ij jk
  exact triple hr ij jk (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2

end
end Heil.Board
