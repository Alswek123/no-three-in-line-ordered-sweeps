import PairBound

/-! Read the finite enclosure test as a proof of positive solvability. -/
open Finset
namespace PairTest
noncomputable section

def dataVec (n : ℕ) (cs : List Int) : Vec n := fun j => valueAt cs j.val

def Models {n : ℕ} (z : ℝ) (as : List Arm) (p : Price n) : Prop :=
  ∀ cs : List Int, cs.length = n → Holds z (form cs as) (p (dataVec n cs))

theorem terms_ok (i : ℕ) (cs : List Int) {z : ℝ} (hz : |z| ≤ 1)
    (xs : List Item) (k : ℕ)
    (v : Vec xs.length)
    (hh : ∀ j : Fin xs.length, Holds z (form cs (xs.get j).col) (v j))
    (hr : ∀ j : Fin xs.length, 0 < (xs.get j).r) :
    Holds z (terms i cs xs k).est (∑ j, v j * (xs.get j).w) ∧
    (H:ℝ) * (∑ j, |v j - (if i=k+j.val then (P:ℝ) else 0)| * (xs.get j).r)
       ≤ ((terms i cs xs k).err:ℝ) := by
  induction xs generalizing k with
  | nil => simp [terms,Holds,box,center]
  | cons x xs ih =>
    change Vec (xs.length+1) at v
    have ha := ih (k+1) (fun j => v j.succ) (fun j => hh j.succ) (fun j => hr j.succ)
    have h₀ : Holds z (form cs x.col) (v 0) := hh ⟨0,by simp⟩
    constructor
    · change Holds z _ (∑ j : Fin (xs.length+1), v j * ((x::xs).get j).w)
      rw [Fin.sum_univ_succ]
      simp only [List.get_cons_zero,List.get_cons_succ,terms]
      rw [mul_comm (v 0)]
      exact (h₀.times x.w).plus ha.1
    · change (H:ℝ) * (∑ j : Fin (xs.length+1), |v j - (if i=k+j.val then (P:ℝ) else 0)| * ((x::xs).get j).r) ≤ _
      rw [Fin.sum_univ_succ,mul_add]
      simp only [Fin.val_zero,Nat.add_zero,List.get_cons_zero,List.get_cons_succ,Fin.val_succ,
        terms,Int.cast_add,Int.cast_mul]
      apply add_le_add
      · rw [← mul_assoc]
        have h : 0 < (x.r:ℝ) := by exact_mod_cast (show 0 < x.r from hr ⟨0,by simp⟩)
        exact mul_le_mul_of_nonneg_right ((h₀.minus (holds_diag i k z)).mag hz) h.le
      · simpa only [Nat.add_assoc,Nat.add_comm 1] using ha.2

theorem subcheck {xs : List Item} {rhs : List Arm} (h : verify xs rhs = true)
    (i : Fin xs.length) : checkRow xs rhs i.val (xs.get i) = true := by
  have hw : i.val < (xs.zipIdx).length := by simp
  have hh := List.all_eq_true.mp h _ (List.getElem_mem hw)
  simpa only [List.getElem_zipIdx,Nat.zero_add,List.get_eq_getElem] using hh

theorem solve {xs : List Item} {rhs : List Arm} (h : verify xs rhs = true)
    {z : ℝ} (hz : |z| ≤ 1) (v : Fin xs.length → Price xs.length) (b : Price xs.length)
    (hv : ∀ j, Models z (xs.get j).col (v j)) (hb : Models z rhs b) :
    ∃ q : Vec xs.length, (∀ i, 0 < q i) ∧ ∀ u, (∑ j, v j u * q j) = b u := by
  let C : Fin xs.length → Vec xs.length := fun j => dataVec _ (xs.get j).row
  let w : Vec xs.length := fun j => (xs.get j).w
  let r : Vec xs.length := fun j => (xs.get j).r
  have checks := fun i => of_decide_eq_true (subcheck h i)
  have hr (j : Fin xs.length) : 0 < (xs.get j).r := (checks j).2.1
  have hr' (j : Fin xs.length) : 0 < r j := by unfold r; exact_mod_cast hr j
  have hw (j : Fin xs.length) : r j < w j := by unfold r w; exact_mod_cast (checks j).2.2.1
  apply feasible v b C w r ppos hr' hw
  intro i
  let c := (xs.get i).row
  have hn : c.length = xs.length := (checks i).1
  obtain ⟨s,t⟩ := terms_ok i.val c hz xs 0 (fun j => v j (C i))
    (fun j => hv j c hn) hr
  have y : Holds z (form c rhs) (b (C i)) := hb c hn
  have w₁ := (s.minus (y.times P)).mag hz
  have hh : (mag (minus (terms i.val c xs 0).est (times P (form c rhs))):ℝ) +
      (terms i.val c xs 0).err < (H:ℝ)*P*(xs.get i).r := by exact_mod_cast (checks i).2.2.2
  simp only [Nat.zero_add] at t
  apply lt_of_mul_lt_mul_left _ hpos.le
  rw [mul_add,← mul_assoc]
  apply lt_of_le_of_lt (add_le_add w₁ _) hh
  simpa only [delta,Fin.ext_iff,r] using t

end
end PairTest
