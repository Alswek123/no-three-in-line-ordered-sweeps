import ArcBoard

/-! Long windows with both projections injective. -/
noncomputable section
open Finset
namespace ArcLift
variable {p n : ℕ} [Fact p.Prime] {S : Board} {y : ZMod p → ZMod p}

lemma support_size (g : Graph S p y) :
    (S.image (row p)).card = (S.image (col p)).card := by
  rw [← card_image_of_injOn g.inj,image_image]
  exact congrArg Finset.card (image_congr g.onGraph)

lemma total_load (p : ℕ) (S : Board) :
    (∑ i ∈ S.image (col p), load p S i) = (S.card:ℝ) := by
  have maps : ∀ x ∈ S, col p x ∈ S.image (col p) := fun x hx => mem_image_of_mem _ hx
  simpa [load,fiber] using sum_fiberwise_of_maps_to maps (fun _ => (1:ℝ))

lemma total_cost (p n : ℕ) (S : Board) (s : ℤ) :
    (∑ i ∈ S.image (col p), costAt p n S s i) = ∑ v ∈ S, bill p n s v :=
  sum_fiberwise_of_maps_to (fun _ hx => mem_image_of_mem (col p) hx) _

lemma upper_cost (g : Graph S p y) (b : Four n S) :
    (∑ i ∈ S.image (col p), costAt p n S 1 i) +
    (∑ i ∈ S.image (col p), costAt p n S (-1) i) ≤
    32*p*((n:ℝ)/p)^3-32*((p:ℝ)-(S.image (col p)).card)*
    (((n/p:ℕ):ℝ)^3-(n/p:ℕ))+8*∑ i ∈ S.image (col p), load p S i := by
  rw [total_cost,total_cost,both_bills,total_load]
  have hx := axial_cost (p:=p) b.left b.column
  have hy := axial_cost (p:=p) b.right b.row
  change 6*(∑ x ∈ S, (centered p n x.2)^2) ≤ (p:ℝ)*(n/(p:ℝ))^3-
    ((p:ℝ)-(S.image (row p)).card)*(((n/p:ℕ):ℝ)^3-(n/p:ℕ)) at hy
  rw [support_size g] at hy
  unfold col at hy ⊢
  linarith only [hx,hy]

/-- If the occupied residues of a four-direction board lie on a partial
permutation with no three collinear over the prime field, every square of
side at least six periods satisfies the strict eight-fifths bound. -/
theorem long_injective (large : 6*p ≤ n) (b : Four n S) (g : Graph S p y) :
    5*S.card < 8*n := by
  let q := ((n/p:ℕ):ℝ)
  let r := ((n%p:ℕ):ℝ)/(p:ℝ)
  have pos := prime_pos p
  have hp : 0 < (p:ℝ) := by exact_mod_cast pos
  have hq : 6 ≤ q := by unfold q; exact_mod_cast (Nat.le_div_iff_mul_le pos).mpr large
  have hr : 0 ≤ r := by unfold r; positivity
  have hu : r ≤ 1 := by
    apply (div_le_iff₀ hp).mpr
    rw [one_mul]
    exact_mod_cast (Nat.mod_lt n pos).le
  have rem : (p:ℝ)*r = (n%p:ℕ) := mul_div_cancel₀ _ hp.ne'
  have len : (q+r)*p = (n:ℝ) := by
    rw [add_mul,mul_comm r,rem,mul_comm,add_comm]
    unfold q
    exact_mod_cast Nat.mod_add_div n p
  have ratio : q+r = (n:ℝ)/p := (eq_div_iff hp.ne').mpr len
  have ne : ((1:ℤ):ZMod p) ≠ 0 := by simp
  have ne' : ((-1:ℤ):ZMod p) ≠ 0 := by simp
  have res : (∑ i ∈ S.image (col p), load p S i) < 8/5*(q+r)*Fintype.card (ZMod p) := by
    apply bound_of_moments g.simple g.inj ne ne' (load p S)
      (costAt p n S 1) (costAt p n S (-1)) hq hr hu
    · intro i _
      unfold load
      positivity
    · intro i _
      have c := cap_block (a:=i) b.left b.column
      unfold load col
      dsimp only [q]
      split at c <;> linarith only [c]
    · rw [ZMod.card,rem]
      exact long_blocks (p:=p) b.left b.column
    · exact fun i _ => site_estimate g _ _ b.diff i
    · exact fun i _ => site_estimate g _ _ b.add i
    · exact fun i _ => isolated_estimate g b i
    · exact group_estimate g _ _ b.diff
    · exact group_estimate g _ _ b.add
    · rw [ZMod.card,ratio]
      exact upper_cost g b
  rw [total_load,ZMod.card,mul_assoc,len] at res
  exact_mod_cast (show (5:ℝ)*S.card < 8*n by linarith only [res])

#print axioms ArcLift.long_injective
end ArcLift
