import Channels

namespace Board.Profile
noncomputable section
open MeasureTheory Set Filter

variable (u : Profile)

theorem strip_order :
    0 < 1-u.d ∧ 1-u.d < 1-u.c ∧ 1-u.c < 1-u.p ∧ 1-u.p < 1 ∧
    0 < 1-u.g ∧ 1-u.g < 1-u.f ∧ 1-u.f < 1-u.e ∧ 1-u.e < 1 := by
  unfold c d e f
  repeat' constructor
  all_goals linarith only [u.bh.1,u.bh.2,u.bp.1,u.bp.2,u.bg.1,u.bg.2]

theorem mag_law {μ : Measure Planar} (sat : u.Saturated μ) {T : Set ℝ}
    (ht : MeasurableSet T) (b : T ⊆ Ioo 0 (1-u.p)) :
    (pool μ large small).restrict T = fourLengths T := by
  apply pooled_band large_cont small_cont continuous_fst continuous_snd sorted_pair
    sat.fullR sat.fullS ht (fun _ h => (b h).1)
  intro t h
  exact ⟨(b h).2,by linarith only [(b h).2,u.bp.1]⟩

theorem axis_law {μ : Measure Planar} (sat : u.Saturated μ) {T : Set ℝ}
    (ht : MeasurableSet T) (b : T ⊆ Ioo (1-u.g) 1) :
    (pool μ sumMag diffMag).restrict T = fourLengths T := by
  have a : 0 < 1-u.g := by linarith only [u.bg.2]
  apply pooled_band sum_cont diff_cont (show Continuous addLine by unfold addLine; fun_prop)
    (show Continuous subLine by unfold subLine; fun_prop) opposite_pair sat.fullT sat.fullD ht
    (fun _ h => a.trans (b h).1)
  intro t h
  exact ⟨(b h).1,(b h).2.le⟩

theorem mag_disjoint :
    Disjoint u.inStrip u.midStrip ∧ Disjoint u.midStrip u.outStrip ∧ Disjoint u.inStrip u.outStrip := by
  obtain ⟨_,s,_⟩ := u.strip_order
  have iv {a b c d : ℝ} (h : b ≤ c) : Disjoint (Ioo a b) (Ioo c d) :=
    Set.disjoint_left.mpr (fun _ p q => by linarith only [h,p.2,q.1])
  exact ⟨iv le_rfl,iv le_rfl,iv s.le⟩

theorem axis_disjoint : Disjoint u.sumStrip u.pieces := by
  rw [Set.disjoint_left]
  intro _ s p
  rcases p with h|h
  · exact lt_asymm s.1 h.2
  exact lt_asymm s.2 h.1

structure SplitMarginals (μ : Measure Planar) : Prop where
  center : pool (μ.restrict u.heart) large small = fourLengths u.midStrip
  center_sum : (μ.restrict u.heart).map sumMag = fourLengths u.sumStrip
  outer_large : (μ.restrict u.heartᶜ).map large = fourLengths u.outStrip
  outer_small : (μ.restrict u.heartᶜ).map small = fourLengths u.inStrip
  outer_both : pool (μ.restrict u.heartᶜ) sumMag diffMag = fourLengths u.pieces

theorem projection_split {μ : Measure Planar} (h : DiamondPacking μ) (sat : u.Saturated μ) :
    u.SplitMarginals μ := by
  obtain ⟨a,b,c,d,e,f,g,i⟩ := u.strip_order
  have hm : (pool μ large small).restrict u.midStrip = fourLengths u.midStrip :=
    u.mag_law sat measurableSet_Ioo (fun _ w => ⟨a.trans w.1,w.2.trans c⟩)
  have ho : (pool μ large small).restrict u.outStrip = fourLengths u.outStrip :=
    u.mag_law sat measurableSet_Ioo (fun _ w => ⟨(a.trans b).trans w.1,w.2⟩)
  have hi : (pool μ small large).restrict u.inStrip = fourLengths u.inStrip := by
    rw [show pool μ small large = pool μ large small from add_comm _ _]
    exact u.mag_law sat measurableSet_Ioo (fun _ w => ⟨w.1,w.2.trans (b.trans c)⟩)
  have hs : (pool μ sumMag diffMag).restrict u.sumStrip = fourLengths u.sumStrip :=
    u.axis_law sat measurableSet_Ioo (fun _ w => ⟨f.trans w.1,w.2.trans i⟩)
  have mt : MeasurableSet u.pieces := measurableSet_Ioo.union measurableSet_Ioo
  have ht : (pool μ sumMag diffMag).restrict u.pieces = fourLengths u.pieces := by
    apply u.axis_law sat mt
    rintro _ (k|k)
    · exact ⟨k.1,k.2.trans (g.trans i)⟩
    exact ⟨(f.trans g).trans k.1,k.2⟩
  obtain ⟨im,mo,io⟩ := u.mag_disjoint
  have p := Set.disjoint_left.mp im
  have q := Set.disjoint_left.mp mo
  have r := Set.disjoint_left.mp io
  have s := Set.disjoint_left.mp u.axis_disjoint
  have z : ∀ v : ℝ, v < 1-u.g → v ∉ u.pieces := by
    rintro _ k (l|l)
    · linarith only [k,l.1]
    linarith only [k,l.1,f,g]
  have t : ∀ v : ℝ, v < 1-u.g → v ∉ u.sumStrip :=
    fun _ k l => by linarith only [f,k,l.1]
  have led := u.routed h sat
  refine ⟨select_pooled large_cont small_cont measurableSet_Ioo hm ?_ ?_,
    select_one sum_cont diff_cont measurableSet_Ioo hs ?_ ?_,
    select_one large_cont small_cont measurableSet_Ioo ho ?_ ?_,
    select_one small_cont large_cont measurableSet_Ioo hi ?_ ?_,
    select_pooled sum_cont diff_cont mt ht ?_ ?_⟩
  all_goals filter_upwards [led] with v hv
  · rcases hv with ⟨a,l,_⟩|⟨a,l,_⟩
    · exact iff_of_true l a
    exact iff_of_false (fun k => q k l) a
  · rcases hv with ⟨a,_,k,_⟩|⟨a,_,k,_⟩
    · exact iff_of_true k a
    exact iff_of_false (p k) a
  · rcases hv with ⟨a,_,_,k,_⟩|⟨a,_,_,k,_⟩
    · exact iff_of_true k a
    exact iff_of_false (fun j => s j k) a
  · rcases hv with ⟨_,_,_,_,k⟩|⟨_,_,_,_,k⟩
    · exact t _ k
    exact fun j => s j (.inl k)
  · rcases hv with ⟨a,l,_⟩|⟨a,l,_⟩
    · exact iff_of_false (q l) (fun k => k a)
    exact iff_of_true l a
  · rcases hv with ⟨_,_,k,_⟩|⟨_,_,k,_⟩
    · exact q k
    exact r k
  · rcases hv with ⟨a,_,k,_⟩|⟨a,_,k,_⟩
    · exact iff_of_false (fun j => p j k) (fun l => l a)
    exact iff_of_true k a
  · rcases hv with ⟨_,l,_⟩|⟨_,l,_⟩
    · exact fun j => p j l
    exact fun j => r j l
  · rcases hv with ⟨a,_,_,k,_⟩|⟨a,_,_,k,_⟩
    · exact iff_of_false (s k) (fun j => j a)
    exact iff_of_true k a
  rcases hv with ⟨a,_,_,_,k⟩|⟨a,_,_,_,k⟩
  · exact iff_of_false (z _ k) (fun j => j a)
  exact iff_of_true (.inl k) a

theorem length_from_law {F : Planar → ℝ} {μ : Measure Planar} (hf : Continuous F)
    {a b : ℝ} (h : a ≤ b) (law : μ.map F = fourLengths (Ioo a b)) :
    μ.real univ = 4*(b-a) := by
  have z := congrArg (fun ν : Measure ℝ => ν univ) law
  change μ.map F univ = fourLengths (Ioo a b) univ at z
  rw [Measure.map_apply hf.measurable MeasurableSet.univ,preimage_univ] at z
  unfold fourLengths at z
  simp only [Measure.add_apply,Measure.restrict_apply_univ,Real.volume_Ioo] at z
  rw [measureReal_def,z]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness)
    (by finiteness), ENNReal.toReal_ofReal (sub_nonneg.mpr h)]
  ring

theorem split_mass {μ : Measure Planar} (k : u.SplitMarginals μ) :
    μ.real u.heart = 4*u.h ∧ μ.real u.heartᶜ = 4*(1-u.d) := by
  obtain ⟨a,_,_,_,_,_,g,_⟩ := u.strip_order
  have p := length_from_law sum_cont g.le k.center_sum
  have q := length_from_law small_cont a.le k.outer_small
  rw [measureReal_def,Measure.restrict_apply_univ] at p q
  rw [measureReal_def,measureReal_def,p,q]
  unfold e f
  constructor <;> ring

end
end Board.Profile
