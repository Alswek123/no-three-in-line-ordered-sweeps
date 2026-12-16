import RankMatrix
import Mixture

/-! Each column is a moment test multiplied by a positive factor.
The same recurrence specializes to the residue table. -/
namespace Board.Rank
noncomputable section

theorem cast_code (z : Z) : (code z : R) = red z := by
  let x := z.x+z.y*178+z.z*178^2
  have h : 0 ≤ x % 10007 := Int.emod_nonneg _ (by decide)
  change ((x%10007).toNat : R) = _
  rw [← Int.cast_natCast,Int.toNat_of_nonneg h]
  have e : ((x % 10007 : ℤ) : R) = (x : R) := ZMod.intCast_mod x 10007
  rw [e]
  simp only [red,x,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]

theorem cast_reduce (a : Nat) : ((a % 10007 : Nat) : R) = a := ZMod.natCast_mod _ _

variable {r : Root}

theorem run_rel (a b c : Z) (n : ℕ) :
    let s := run (code a) (code b) (code c) n
    let x := ev r a
    let y := ev r b
    let z := ev r c
    Rel r (z^n) s.c ∧ Rel r (H₂ y z n) s.bc ∧ Rel r (H₃ x y z n) s.abc ∧
      Rel r (H₄ x x y z n) s.aabc := by
  have A : Rel r (ev r a) (code a) := ⟨a,rfl,(cast_code a).symm⟩
  have B : Rel r (ev r b) (code b) := ⟨b,rfl,(cast_code b).symm⟩
  have C : Rel r (ev r c) (code c) := ⟨c,rfl,(cast_code c).symm⟩
  induction n with
  | zero =>
    simp only [run,H₂,H₃,H₄,pow_zero,Nat.cast_one]
    exact ⟨Rel.one,Rel.one,Rel.one,Rel.one⟩
  | succ n ih =>
    obtain ⟨i,j,k,l⟩ := ih
    have p := C.mul i
    have q := (B.mul j).add p
    have u := (A.mul k).add q
    have v := (A.mul l).add u
    simp only [run,cast_reduce,Nat.cast_mul,Nat.cast_add,H₄,H₃,H₂,pow_succ']
    exact ⟨p,q,u,v⟩

def single (r : Root) (f : Vertex → Z) (t : Atom) (n : ℕ) :=
  H₄ (ev r (f t.a)) (ev r (f t.a)) (ev r (f t.b)) (ev r (f t.c)) n

def column (r : Root) (t : Atom) (s : Test) :=
  match s.1 with
  | .x => single r Vertex.u t s.2
  | .y => single r Vertex.v t s.2
  | .both => single r posDiag t s.2 + single r negDiag t s.2

theorem single_rel (f : Vertex → Z) (t : Atom) (n : ℕ) :
    Rel r (single r f t n) (one f t n) :=
  (run_rel (r:=r) (f t.a) (f t.b) (f t.c) n).2.2.2

theorem column_rel (t : Atom) (s : Test) :
    Rel r (column r t s) (value t s) := by
  rcases s with ⟨j,n⟩
  cases j with
  | x => exact single_rel Vertex.u t n
  | y => exact single_rel Vertex.v t n
  | both =>
    simp only [column,value,cast_reduce,Nat.cast_add]
    exact (single_rel posDiag t n).add (single_rel negDiag t n)

def profiles (r : Root) : Matrix Idx Idx ℝ := fun i j => column r (entry i) (probe j)

set_option maxRecDepth 8192 in
theorem rank (h : matrix.det ≠ 0) (r : Root) : IsUnit (profiles r) :=
  specialize (r:=r) (M:=profiles r) (N:=matrix) (fun i j => column_rel (entry i) (probe j)) h

end
end Board.Rank
