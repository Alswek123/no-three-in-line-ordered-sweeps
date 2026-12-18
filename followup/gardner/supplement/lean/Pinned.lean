import GridCover

/-!
Ordered pairs through a prescribed point. No distributional assumption on
the cap to be extended occurs in the counting argument.
-/
namespace Planting

open Fifths Finset
variable {N H j : ℕ} {x y z : Site}

def pins (N : ℕ) (z : Site) : Finset (Site × Site) :=
  (board N ×ˢ board N).filter fun e =>
    e.1 ≠ z ∧ e.2 ≠ e.1 ∧ det z e.1 e.2 = 0

lemma dyadic {h : ℕ} (p : 0 < h) (u : h ≤ 2^j) :
    ∃ i ∈ range (j+1), h ≤ 2^i ∧ 2^i ≤ 2*h := by
  induction j with
  | zero => exact ⟨0, mem_range.mpr (by omega), u, by simp; omega⟩
  | succ j ih =>
    by_cases a : h ≤ 2^j
    · obtain ⟨i,hi,v,w⟩ := ih a
      exact ⟨i, mem_range.mpr (by have := mem_range.mp hi; omega), v, w⟩
    · exact ⟨j+1, mem_range.mpr (by omega), u, by rw [pow_succ]; omega⟩

def box (H : ℕ) : Finset Site := Fintype.piFinset fun _ : Fin 2 => Icc (-(H:ℤ)) (H:ℤ)

def ray (z d : Site) (a : ℤ) : Site := fun i => z i + a*d i

def shell (N H : ℕ) (z : Site) : Finset (Site × Site) :=
  let q : ℤ := (↑(2*N/H) : ℤ)
  (box H ×ˢ (Icc (1:ℤ) q ×ˢ Icc (-q) q)).image fun e =>
    (ray z e.1 e.2.1, ray z e.1 e.2.2)

lemma shell_count (z : Site) (p : 1 ≤ H) :
    (shell N H z).card ≤ 108*N^2 := by
  let q := 2*N/H
  have bc : (box H).card ≤ (3*H)^2 := by
    rw [box,Fintype.card_piFinset_const,Int.card_Icc]
    apply Nat.pow_le_pow_left
    omega
  have a₀ (s : ℕ) : (Icc (1:ℤ) (s:ℤ)).card = s := by rw [Int.card_Icc]; omega
  have ac := a₀ q
  have t₀ (s : ℕ) : (Icc (-(s:ℤ)) (s:ℤ)).card = 2*s+1 := by rw [Int.card_Icc]; omega
  have tc := t₀ q
  have a : q * (2*q+1) ≤ 3*q^2 := by
    rcases Nat.eq_zero_or_pos q with e|e
    · simp [e]
    · nlinarith [Nat.le_mul_of_pos_left q e]
  have b : H*q ≤ 2*N := Nat.mul_div_le _ _
  unfold shell
  refine card_image_le.trans ?_
  rw [card_product,card_product,ac,tc]
  calc
    _ ≤ (3*H)^2 * (3*q^2) := Nat.mul_le_mul bc a
    _ = 27*(H*q)^2 := by ring
    _ ≤ 27*(2*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _)
    _ = _ := by ring

lemma in_shell (hz : z ∈ board N) (hx : x ∈ board N) (hy : y ∈ board N)
    (nx : x ≠ z) (h : det z x y = 0) (lo : height z x ≤ H) (hi : H ≤ 2*height z x) :
    (x,y) ∈ shell N H z := by
  obtain ⟨t,rfl⟩ := lattice_line nx h
  have pp := (height_pos nx).trans_le lo
  have a : common z x ≤ 2*N/H := by
    apply (Nat.le_div_iff_mul_le pp).mpr
    calc
      _ ≤ common z x * (2*height z x) := Nat.mul_le_mul_left _ hi
      _ = 2 * spanSize z x := by rw [← height_span]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (board_span hz hx)
  have b : t.natAbs ≤ 2*N/H := by
    apply (Nat.le_div_iff_mul_le pp).mpr
    calc
      _ ≤ t.natAbs * (2*height z x) := Nat.mul_le_mul_left _ hi
      _ = 2 * (height z x * t.natAbs) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (along_bound nx hz hy)
  have d : step z x ∈ box H := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have v := (step_le nx i).trans lo
    exact mem_Icc.mpr (by omega)
  have c := common_pos nx
  refine mem_image.mpr ⟨(step z x, (common z x:ℤ), t), mem_product.mpr
    ⟨d, mem_product.mpr ⟨mem_Icc.mpr (by dsimp; omega), mem_Icc.mpr (by dsimp; omega)⟩⟩, ?_⟩
  change (ray z (step z x) (common z x),along t (z,x)) = _
  refine Prod.ext ?_ rfl
  funext i
  change z i + common z x * step z x i = x i
  rw [step_mul]
  ring

theorem pinned_bound (hz : z ∈ board N) (u : N ≤ 2^j) :
    (pins N z).card ≤ (j+1)*(108*N^2) := by
  have sub : pins N z ⊆ (range (j+1)).biUnion (fun i => shell N (2^i) z) := by
    rintro ⟨x,y⟩ he
    obtain ⟨h,nx,_,d⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp h
    have a : height z x ≤ N := (Nat.div_le_self ..).trans (board_span hz hx)
    obtain ⟨i,hi,l,v⟩ := dyadic (height_pos nx) (a.trans u)
    exact mem_biUnion.mpr ⟨i,hi,in_shell hz hx hy nx d l v⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa using (sum_le_sum (s:=range (j+1))
    (fun i _ => shell_count (N:=N) (H:=2^i) z (Nat.succ_le_of_lt (by positivity))))

end Planting
