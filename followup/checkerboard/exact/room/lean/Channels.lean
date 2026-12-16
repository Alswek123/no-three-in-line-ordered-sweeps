import Routing

namespace Board.Profile
noncomputable section
open MeasureTheory Set Filter

def large (p : Planar) := max |p.1| |p.2|
def small (p : Planar) := min |p.1| |p.2|
def sumMag (p : Planar) := large p + small p
def diffMag (p : Planar) := large p - small p

theorem large_cont : Continuous large := by unfold large; fun_prop
theorem small_cont : Continuous small := by unfold small; fun_prop
theorem sum_cont : Continuous sumMag := large_cont.add small_cont
theorem diff_cont : Continuous diffMag := large_cont.sub small_cont

theorem sorted_pair (p : Planar) :
    (large p = |p.1| ∧ small p = |p.2|) ∨ (large p = |p.2| ∧ small p = |p.1|) := by
  rcases le_total |p.2| |p.1| with a|a
  · exact .inl ⟨max_eq_left a,min_eq_right a⟩
  exact .inr ⟨max_eq_right a,min_eq_left a⟩

theorem opposite_pair (p : Planar) :
    (sumMag p = |addLine p| ∧ diffMag p = |subLine p|) ∨
    (sumMag p = |subLine p| ∧ diffMag p = |addLine p|) := by
  have a : sumMag p = |p.1|+|p.2| := max_add_min _ _
  have b : diffMag p = |(|p.1| - |p.2|)| := by
    unfold diffMag large small
    rcases le_total |p.2| |p.1| with s|s
    · rw [max_eq_left s,min_eq_right s,abs_of_nonneg (sub_nonneg.mpr s)]
    rw [max_eq_right s,min_eq_left s,abs_of_nonpos (sub_nonpos.mpr s)]
    ring
  rw [a,b]
  unfold addLine subLine
  rcases le_total 0 p.1 with x|x <;> rcases le_total 0 p.2 with y|y
  · left
    rw [abs_of_nonneg x,abs_of_nonneg y,abs_of_nonneg (add_nonneg x y)]
    exact ⟨rfl,rfl⟩
  · right
    rw [abs_of_nonneg x,abs_of_nonpos y,abs_of_nonneg (sub_nonneg.mpr (y.trans x)),sub_neg_eq_add,
        sub_eq_add_neg]
    exact ⟨rfl,rfl⟩
  · right
    rw [abs_of_nonpos x,abs_of_nonneg y,abs_of_nonpos (sub_nonpos.mpr (x.trans y)),
        show -p.1-p.2 = -(p.1+p.2) by ring,abs_neg]
    exact ⟨by ring,rfl⟩
  left
  rw [abs_of_nonpos x,abs_of_nonpos y,abs_of_nonpos (add_nonpos x y),
    show -p.1- -p.2 = -(p.1-p.2) by ring,abs_neg]
  exact ⟨by ring,rfl⟩

variable (u : Profile)

def heart := {p : Planar | u.middle (first p.1 p.2) (last p.1 p.2)}
def midStrip := Ioo (1-u.d) (1-u.c)
def outStrip := Ioo (1-u.c) (1-u.p)
def inStrip := Ioo 0 (1-u.d)
def sumStrip := Ioo (1-u.f) (1-u.e)
def pieces := Ioo (1-u.g) (1-u.f) ∪ Ioo (1-u.e) 1

def splitLaw (p : Planar) : Prop :=
  (p ∈ u.heart ∧ large p ∈ u.midStrip ∧ small p ∈ u.midStrip ∧
   sumMag p ∈ u.sumStrip ∧ diffMag p < 1-u.g) ∨
  (p ∉ u.heart ∧ large p ∈ u.outStrip ∧ small p ∈ u.inStrip ∧
   sumMag p ∈ u.pieces ∧ diffMag p ∈ Ioo (1-u.g) (1-u.f))

theorem clear_lines {μ : Measure Planar} (pack : DiamondPacking μ) (a : ℝ) :
    ∀ᵐ p ∂μ, large p ≠ a ∧ small p ≠ a ∧ sumMag p ≠ a ∧ diffMag p ≠ a := by
  filter_upwards [off_break continuous_fst pack.first a,off_break continuous_snd pack.last a,
    off_break (show Continuous addLine by unfold addLine; fun_prop) pack.plus a,
    off_break (show Continuous subLine by unfold subLine; fun_prop) pack.minus a] with p i j k l
  rcases sorted_pair p with ⟨s,t⟩|⟨s,t⟩ <;>
    rcases opposite_pair p with ⟨q,r⟩|⟨q,r⟩ <;> rw [s,t,q,r] <;> exact ⟨by assumption,by assumption,
      by assumption,by assumption⟩

theorem routed {μ : Measure Planar} (pack : DiamondPacking μ) (sat : u.Saturated μ) :
    ∀ᵐ p ∂μ, u.splitLaw p := by
  filter_upwards [sat.support,clear_lines pack 0,clear_lines pack 1,clear_lines pack (1-u.p),
    clear_lines pack (1-u.c),clear_lines pack (1-u.d),clear_lines pack (1-u.e),
    clear_lines pack (1-u.f),clear_lines pack (1-u.g)] with p h a b l mc md e f g
  have occ := h.2
  change u.Locus (1-large p) (1-small p) at occ
  obtain ⟨xz,z1,ht,k⟩ := occ
  have k₁ : sumMag p = large p + small p := rfl
  have k₂ : diffMag p = large p - small p := rfl
  change u.middle (1-large p) (1-small p) ∨ u.outer (1-large p) (1-small p) at k
  rcases k with k|k
  · left
    refine ⟨k,?_,?_,?_,?_⟩
    · exact ⟨lt_of_le_of_ne (by linarith only [xz,k.2.1]) md.1.symm,
              lt_of_le_of_ne (by linarith only [k.1]) mc.1⟩
    · exact ⟨lt_of_le_of_ne (by linarith only [k.2.1]) md.2.1.symm,
              lt_of_le_of_ne (by linarith only [k.1,xz]) mc.2.1⟩
    · exact ⟨lt_of_le_of_ne (by linarith only [k₁,k.2.2.2]) f.2.2.1.symm,
              lt_of_le_of_ne (by linarith only [k₁,k.2.2.1]) e.2.2.1⟩
    have cd : u.d-u.c = 2*u.h := by unfold c d; ring
    linarith only [k₂,cd,k.1,k.2.1,u.bh.2,u.bg.2]
  right
  obtain ⟨px,xc,dz,ij,fy,yg⟩ := k
  have r : 1-u.c < large p := lt_of_le_of_ne (by linarith only [xc]) mc.1.symm
  refine ⟨?_,⟨r,lt_of_le_of_ne (by linarith only [px]) l.1⟩,
    ⟨lt_of_le_of_ne (by linarith only [z1]) a.2.1.symm,lt_of_le_of_ne (by linarith only [dz]) md.2.1⟩,
    ?_,⟨lt_of_le_of_ne (by linarith only [k₂,yg]) g.2.2.2.symm,
      lt_of_le_of_ne (by linarith only [k₂,fy]) f.2.2.2⟩⟩
  · intro kh
    change u.middle (1-large p) (1-small p) at kh
    linarith only [kh.1,r]
  rcases ij with t|t
  · exact .inr ⟨lt_of_le_of_ne (by linarith only [k₁,t]) e.2.2.1.symm,
                lt_of_le_of_ne (by linarith only [k₁,ht]) b.2.2.1⟩
  exact .inl ⟨lt_of_le_of_ne (by linarith only [k₁,z1,yg]) g.2.2.1.symm,
               lt_of_le_of_ne (by linarith only [k₁,t]) f.2.2.1⟩

end
end Board.Profile
