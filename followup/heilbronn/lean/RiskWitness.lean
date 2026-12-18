import GeoIncidence

namespace Heil.Risk
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {n B R : ℕ} {v w : Site n}

def diffX (i r : Site n) : ℤ := (r.1.val:ℤ) - i.1.val
def diffY (i r : Site n) : ℤ := (r.2.val:ℤ) - i.2.val

def witnessKey (v w : Site n) (p : Site n × Site n) : (ℤ × ℤ) × ℤ :=
  ((area p.1 p.2 v - area p.1 p.2 w,
    if v.1 = w.1 then diffY p.1 p.2 else diffX p.1 p.2), area p.1 p.2 v)

lemma witness_mem {i r : Site n} (hb : (area i r v).natAbs ≤ B)
    (hc : (area i r w).natAbs ≤ B) :
    witnessKey v w (i,r) ∈ (offsets (2*B) ×ˢ offsets n) ×ˢ offsets B := by
  apply mem_product.mpr
  refine ⟨mem_product.mpr ⟨offsets_mem ?_, offsets_mem ?_⟩,offsets_mem hb⟩
  · change (area i r v - area i r w).natAbs ≤ 2 * B
    omega
  · change (if v.1 = w.1 then diffY i r else diffX i r).natAbs ≤ n
    split <;> simp only [diffY,diffX] <;> omega

lemma key_diff {i r k l : Site n} (hvw : v ≠ w)
    (e : witnessKey v w (i,r) = witnessKey v w (k,l)) :
    diffX i r = diffX k l ∧ diffY i r = diffY k l := by
  simp only [witnessKey, Prod.mk.injEq] at e
  obtain ⟨⟨d,t⟩,_⟩ := e
  have z : (diffX i r - diffX k l)*((v.2.val:ℤ) - w.2.val) =
      (diffY i r - diffY k l)*((v.1.val:ℤ) - w.1.val) := by
    unfold diffX diffY
    unfold area at d
    linarith only [d]
  by_cases a : v.1 = w.1
  · rw [if_pos a, if_pos a] at t
    rw [t,sub_self,zero_mul] at z
    have b : (v.2.val:ℤ)-w.2.val ≠ 0 := by
      intro p
      exact hvw (Prod.ext a (Fin.ext (by omega)))
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_right b),t⟩
  · rw [if_neg a, if_neg a] at t
    rw [t,sub_self,zero_mul] at z
    have b : (v.1.val:ℤ)-w.1.val ≠ 0 := by
      intro p
      exact a (Fin.ext (by omega))
    exact ⟨t,sub_eq_zero.mp ((mul_eq_zero.mp z.symm).resolve_right b)⟩

lemma key_line {i r k l : Site n} (hvw : v ≠ w)
    (e : witnessKey v w (i,r) = witnessKey v w (k,l)) : k ∈ line i r := by
  obtain ⟨ex,ey⟩ := key_diff hvw e
  have h : area i r v = area k l v := (Prod.mk.inj e).2
  apply geo_mem_line.mpr
  change diffX i r * ((v.2.val:ℤ) - i.2.val) - diffY i r * ((v.1.val:ℤ) - i.1.val) =
    diffX k l * ((v.2.val:ℤ) - k.2.val) - diffY k l * ((v.1.val:ℤ) - k.1.val) at h
  rw [←ex,←ey] at h
  unfold diffX diffY at h
  unfold area
  linarith only [h]

lemma common_fibre (hvw : v ≠ w) (hr : 0 < R) {T : Finset (Site n × Site n)}
    (hh : ∀ p ∈ T, R < height p.1 p.2)
    (eq : ∀ p ∈ T, ∀ q ∈ T, witnessKey v w p = witnessKey v w q) :
    T.card ≤ 1 + n/R := by
  rcases T.eq_empty_or_nonempty with z|⟨⟨i,r⟩,h⟩
  · simp [z]
  have l : R < height i r := hh _ h
  have ne : i ≠ r := by
    rintro rfl
    simp [height,dist,gap] at l
  have a : T.card ≤ (line i r).card := by
    apply card_le_card_of_injOn Prod.fst
    · rintro ⟨k,m⟩ hk
      exact key_line hvw (eq _ h _ hk)
    · rintro ⟨k,m⟩ hk ⟨x,y⟩ hx e
      change k = x at e
      subst x
      obtain ⟨ex,ey⟩ := key_diff hvw (eq _ hk _ hx)
      unfold diffX at ex
      unfold diffY at ey
      exact Prod.ext rfl (Prod.ext (Fin.ext (show m.1.val = y.1.val by omega))
        (Fin.ext (show m.2.val = y.2.val by omega)))
  rw [add_comm]
  exact a.trans ((line_card_height ne).trans (Nat.succ_le_succ (Nat.div_le_div_left l.le hr)))

theorem common_card (hvw : v ≠ w) (hr : 0 < R) {U : Finset (Site n × Site n)}
    (hu : ∀ p ∈ U, R < height p.1 p.2 ∧
      (area p.1 p.2 v).natAbs ≤ B ∧ (area p.1 p.2 w).natAbs ≤ B) :
    U.card ≤ (4*B+1)*(2*n+1)*(2*B+1)*(1+n/R) := by
  let box := (offsets (2*B) ×ˢ offsets n) ×ˢ offsets B
  let fibre := fun z => U.filter fun p => witnessKey v w p = z
  have sub : U ⊆ box.biUnion fibre := by
    rintro ⟨i,r⟩ h
    obtain ⟨_,a,b⟩ := hu _ h
    exact mem_biUnion.mpr ⟨_,witness_mem a b,mem_filter.mpr ⟨h,rfl⟩⟩
  apply (card_le_card sub).trans
  apply (card_biUnion_le_card_mul _ _ (1+n/R) _).trans
  · apply Nat.mul_le_mul_right
    unfold box
    rw [card_product,card_product]
    have x := offsets_card (2*B)
    rw [show 2*(2*B) = 4*B by omega] at x
    exact Nat.mul_le_mul (Nat.mul_le_mul x (offsets_card _)) (offsets_card _)
  · intro z _
    apply common_fibre hvw hr
    · exact fun _ h => (hu _ (mem_filter.mp h).1).1
    · exact fun _ h _ g => (mem_filter.mp h).2.trans (mem_filter.mp g).2.symm

end
end Heil.Risk

