import RankAttach
import RankSpecialize
import Finite

/-! Soundness of the finite right-inverse test. -/
open Matrix
namespace Board.Rank
noncomputable section

abbrev Idx := Fin 120

theorem size_tests : tests.length = 120 := by decide +kernel

def entry (i : Idx) : Atom := atoms.get ⟨i,by rw [countOK];exact i.isLt⟩
def probe (i : Idx) : Test := tests.get ⟨i,by rw [size_tests];exact i.isLt⟩
def matrix : Matrix Idx Idx R := fun i j => (value (entry i) (probe j) : R)

theorem of_entries : List.ofFn entry = atoms := by
  have h := List.ofFn_congr countOK atoms.get
  exact h.symm.trans (List.ofFn_get atoms)

theorem in_atoms (i : Idx) : entry i ∈ atoms := List.get_mem atoms _

theorem coeff (i j : Idx) :
    ((row (entry i)).getD j.val 0 : R) = matrix i j := by
  have h : j.val < tests.length := by rw [size_tests];exact j.isLt
  rw [row,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem h]
  rfl

theorem inner_ok {n : Nat} {a b : List Nat} (ha : a.length = n) (hb : b.length = n) :
    (inner a b : R) =
      ∑ i : Fin n, (a.getD i.val 0 : R) * (b.getD i.val 0 : R) := by
  induction n generalizing a b with
  | zero => simp only [List.length_eq_zero_iff] at ha hb; subst a; subst b; simp [inner]
  | succ n ih =>
    cases a with
    | nil => simp at ha
    | cons x a =>
      cases b with
      | nil => simp at hb
      | cons y b =>
        simp only [List.length_cons,Nat.succ.injEq] at ha hb
        rw [Fin.sum_univ_succ,inner,Nat.cast_add,Nat.cast_mul,ih ha hb]
        simp only [Fin.val_zero,Fin.val_succ,List.getD_cons_zero,List.getD_cons_succ]

theorem scan_ok {v : List Nat} {i l : Nat} {xs : List (List Nat)}
    (h : scan v i l xs = true) (j : Nat) (hj : j < xs.length) :
    (xs.getD j []).length = 120 ∧
    inner v (xs.getD j []) % 10007 = if i=l+j then 1 else 0 := by
  induction xs generalizing l j with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have g := ih h.2 j (by simpa using hj)
      rw [List.getD_cons_succ,← Nat.add_assoc,Nat.add_right_comm]
      exact g

theorem block_ok {a : List (List Nat)} {xs : List Atom} {i : Nat}
    (h : block a i xs = true) (j : Nat) (hj : j < xs.length) :
    check a (xs.get ⟨j,hj⟩) (i+j) = true := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons x xs ih =>
    simp only [block,Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      have g := ih h.2 j (by simpa using hj)
      rw [← Nat.add_assoc,Nat.add_right_comm]
      exact g

theorem invertible {a : List (List Nat)} (s : a.length = 120)
    (h : block a 0 atoms = true) : matrix.det ≠ 0 := by
  haveI : Nontrivial R := ⟨0,1,by decide +kernel⟩
  let Y : Matrix Idx Idx R := fun i j => ((a.getD j.val []).getD i.val 0 : R)
  apply Matrix.det_ne_zero_of_right_inverse (B:=Y)
  ext i j
  have k : check a (entry i) i.val = true := by
    simpa only [Nat.zero_add] using block_ok h i.val (by rw [countOK];exact i.isLt)
  obtain ⟨len,e⟩ := scan_ok k j.val (by rw [s];exact j.isLt)
  have n : (row (entry i)).length = 120 := by rw [row,List.length_map,size_tests]
  have d := congrArg (fun x : Nat => (x : R)) e
  have hmod (x : Nat) : ((x % 10007 : Nat) : R) = x := ZMod.natCast_mod _ _
  simp only [hmod,inner_ok n len,coeff,Nat.zero_add,Fin.val_inj,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero] at d
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact d

end
end Board.Rank
