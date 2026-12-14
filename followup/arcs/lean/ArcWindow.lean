import ArcColumn

open Finset
noncomputable section
namespace ArcLift

variable {p n : ℕ} [Fact p.Prime] {S : Board}

lemma support_window (hp : 7 ≤ p) (large : 6*p ≤ n) (f : Point → ℕ)
    (bounds : ∀ v ∈ S, f v < n) (cap : CapTwo S f)
    (proj : 3*(S.image (residue p f)).card ≤ 2*p+3) :
    5*S.card < 8*n := by
  let I := S.image (residue p f)
  let J := I.filter (fun a => a.val < n%p)
  have jh : J.card ≤ I.card := card_le_card (filter_subset _ _)
  have jr : J.card ≤ n%p := by
    have hd : J.card ≤ (range (n%p)).card :=
      card_le_card_of_injOn ZMod.val (fun a ha => mem_range.mpr (mem_filter.mp ha).2)
        (fun _ _ _ _ h => ZMod.val_injective _ h)
    rwa [card_range] at hd
  have sum : (S.card:ℝ) = ∑ a ∈ I, ((fiber S (residue p f) a).card:ℝ) := by
    have mem : ∀ i ∈ S, residue p f i ∈ I := fun i hi => mem_image_of_mem _ hi
    simpa [fiber] using (sum_fiberwise_of_maps_to mem (fun _ => (1:ℝ))).symm
  have h : (S.card:ℝ) ≤ 2*((I.card:ℝ)*(n/p:ℕ)+J.card) := by
    rw [sum]
    apply le_trans (sum_le_sum (fun a (_ : a ∈ I) => cap_block (a:=a) bounds cap))
    rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_filter,sum_const,
        nsmul_eq_mul,mul_one]
  have hn : S.card ≤ 2*(I.card*(n/p)+J.card) := by exact_mod_cast h
  have ne : p ≠ 9 := by
    intro e
    have t := (Fact.out : Nat.Prime p)
    rw [e] at t
    exact (by decide : ¬Nat.Prime 9) t
  have h0 : 31*I.card < 24*p := by
    change 3*I.card ≤ 2*p+3 at proj
    by_cases sm : p = 7 <;> omega
  have hq := (Nat.le_div_iff_mul_le (prime_pos p)).mpr large
  have g1 := Nat.mul_le_mul_right (n/p-6) (show 10*I.card ≤ 8*p by omega)
  have g2 := Nat.mod_add_div n p
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib] at g1
  have key : (10*I.card)*(n/p)+2*I.card < 8*p*(n/p) := by
    have aux := Nat.mul_le_mul_left (8*p) hq
    omega
  rw [Nat.mul_assoc,Nat.mul_assoc] at key
  omega

def support (p : ℕ) (S : Board) := S.image (fun v => (col p v,row p v))

omit [Fact p.Prime] in
lemma support_col : (support p S).image Prod.fst = S.image (col p) := by
  rw [support,image_image]
  rfl

omit [Fact p.Prime] in
lemma support_row : ((support p S).image Prod.swap).image Prod.fst = S.image (row p) := by
  rw [support,image_image,image_image]
  rfl

/-- All arcs and either choice of axes, with just four integer line families. -/
theorem long_window (hp : 7 ≤ p) (large : 6*p ≤ n) (b : Four n S)
    (arc : Arc (support p S)) : 5*S.card < 8*n := by
  by_cases hor : Set.InjOn (Prod.fst : ZMod p × ZMod p → ZMod p) (support p S)
  · by_cases ver : Set.InjOn (Prod.snd : ZMod p × ZMod p → ZMod p) (support p S)
    · obtain ⟨y,e,inj,simple⟩ := graph_exists arc hor ver
      rw [support_col] at inj simple
      apply long_injective large b (y:=y)
      refine ⟨?_,inj,simple⟩
      intro v hv
      exact e (col p v,row p v) (mem_image_of_mem _ hv)
    · have bad : ¬Set.InjOn (Prod.fst : ZMod p × ZMod p → ZMod p)
          ((support p S).image Prod.swap) := by
        intro h
        apply ver
        intro u hu v hv eq
        have t := h (mem_image_of_mem _ hu) (mem_image_of_mem _ hv) eq
        simpa using congrArg Prod.swap t
      have h := column_bound arc.swap bad
      rw [support_row,ZMod.card] at h
      exact support_window hp large Prod.snd b.right b.row h
  · have h := column_bound arc hor
    rw [support_col,ZMod.card] at h
    exact support_window hp large Prod.fst b.left b.column h

#print axioms ArcLift.long_window
end ArcLift
