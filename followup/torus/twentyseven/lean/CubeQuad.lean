import CubeCharge
import CubeMoment

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

variable {m : ℕ} {c s δ : F}


def coreZ (A : Block S c δ) (s : F) := coord s (A.p (A.middle s))
def sumZ (A : Block S c δ) (s : F) : D := ∑ y, coord s (A.p y)
def coreY (A : Block S c δ) (s : F) : D := (A.p (A.middle s)).2

theorem sumZ_eq (A : Block S c δ) (a : A.a=1) (s : F) :
    sumZ A s = -1 + E (Block.offset c δ s + A.N + s*A.g) := by
  unfold sumZ
  simp_rw [A.coords]
  have o : 3 * off c δ s = E (Block.offset c δ s) :=
    (e_cast (tail (R c-R s*R δ))).symm
  rw [sum_add_distrib,sum_const,card_univ,fCard,nsmul_eq_mul,Nat.cast_ofNat,o,show (∑ y, A.part s y)=A.totalP s from rfl,
    A.total_eq a]
  simp only [map_add]
  ring

theorem four_sum (A : Block S c δ) (h : Cap 27 27 S)
    (p₁ : A.p (A.plus s) ∈ beam S (some s) a t y)
    (p₂ : A.p (A.minus s) ∈ beam S (some s) a t y)
    (q₁ : q ∈ beam S (some s) a t y) (r₁ : r ∈ beam S (some s) a t y)
    (pq : δ ≠ (q.2:F)) (pr : δ ≠ (r.2:F)) (qr : (q.2:F) ≠ r.2) :
    coreZ A s + coord s q + coord s r = sumZ A s +
      I t * (coreY A s + (q.2:D)+(r.2:D)-E δ) := by
  have w := val_four h p₁ p₂ q₁ r₁ (A.both s) (by rw [A.lowY,A.lowY]) (by rw [A.lowY];exact pq)
    (by rw [A.lowY];exact pr) qr
  have x : coord s (A.p (A.plus s))+coord s (A.p (A.minus s))+coreZ A s = sumZ A s :=
    cycle_sum (fun y => coord s (A.p y)) (A.middle s)
  have v : ((A.p (A.plus s)).2:D)+((A.p (A.minus s)).2:D)+coreY A s = E δ :=
    (cycle_sum (fun y => ((A.p y).2:D)) (A.middle s)).trans A.sum_full_y
  unfold value at w
  linear_combination -w+x-I t*v

namespace PairRows
variable (P : PairRows S)
def center (c s : F) : D :=
  coreZ (P.A c) s + coreZ (P.G (c+s)) s + coord s (P.O (c-s)).p
theorem y_centers (c s : F) :
    coreY (P.A c) s + coreY (P.G (c+s)) s + ((P.O (c-s)).p.2:D) = E (P.subtotalS c s) := by
  unfold coreY
  rw [Block.y_full,Block.y_full,Foot.yD,i0,i1,zero_add]
  have g : P.subtotalS c s = (P.A c).middle s + (P.G (c+s)).middle s + (P.O (c-s)).fy := by
    unfold subtotalS subtotal ba bg vo Block.middle
    rw [P.normA,P.normG]
    fring
  rw [g,map_add,map_add]
  ring

theorem a_beam (c s t y j : F)
    (e : B (Z (some s) ((P.A c).p j)) = y) :
    (P.A c).p j ∈ beam S (some s) (c,0) t y := by
  simpa [e] using (((P.A c).beam_eq j s t y).mpr (by simp [e]))

theorem g_beam (c s t y j : F)
    (e : B (Z (some s) ((P.G (c+s)).p j)) = y+t) :
    (P.G (c+s)).p j ∈ beam S (some s) (c,0) t y := by
  simpa only [mul_one,add_sub_cancel_right] using
    (((P.G (c+s)).beam_eq j s t y).mpr (by rw [mul_one];exact e))

theorem o_beam (c s t y : F) (e : P.oz c s = y-t) :
    (P.O (c-s)).p ∈ beam S (some s) (c,0) t y := by
  refine in_box.mpr ⟨in_strip (P.O _).mem tilt_e,?_⟩
  rw [T,Foot.pos]
  change (P.O (c-s)).oz s - t*(-1) = _
  rw [P.O_z,e]
  ring

theorem quartet_a (c s : F) : P.center c s =
    -1 + E ((P.A c).N + s*(P.A c).g + P.θ c s * P.subtotalS c s) := by
  let A := P.A c
  let G := P.G (c+s)
  let O := P.O (c-s)
  let t := P.θ c s
  let w := P.az c s
  have i : A.p (A.plus s) ∈ beam S (some s) (c,0) t w :=
    P.a_beam _ _ _ _ _ ((A.plus_z s).trans (P.A_z c s))
  have j : A.p (A.minus s) ∈ beam S (some s) (c,0) t w :=
    P.a_beam _ _ _ _ _ ((A.minus_z s).trans (P.A_z c s))
  have k : G.p (G.middle s) ∈ beam S (some s) (c,0) t w := by
    apply P.g_beam
    rw [Block.centre,P.normG,P.G_z]
    unfold w t θ
    ring
  have l : O.p ∈ beam S (some s) (c,0) t w := by
    apply P.o_beam
    unfold w t θ
    linear_combination (norm := fring) P.front c s
  have g := four_sum A P.shape.cap i j k l (by rw [Block.lowY];decide)
    (by rw [Foot.y];decide) (by rw [Block.lowY,Foot.y];decide)
  change P.center c s = sumZ A s + I t*(coreY A s+coreY G s+(O.p.2:D)-E 0) at g
  unfold A G O t at g
  rw [P.y_centers,map_zero,sub_zero,e_mul,sumZ_eq _ (P.normA _)] at g
  have f : Block.offset c 0 s = 0 := by simp [Block.offset]
  rw [f,zero_add] at g
  rw [g]
  simp only [map_add]
  ring

theorem quartet_g (c s : F) : P.center c s =
    -1 + E (K c s + (P.G (c+s)).N + s*(P.G (c+s)).g +
      (P.θ c s - 1) * (P.subtotalS c s - 1)) := by
  let A := P.A c
  let G := P.G (c+s)
  let O := P.O (c-s)
  let t := P.θ c s-1
  let w := P.az c s-1
  have i : G.p (G.plus s) ∈ beam S (some s) (c,0) t w := by
    apply P.g_beam
    rw [Block.plus_z,P.G_z]
    unfold w t θ
    fring
  have j : G.p (G.minus s) ∈ beam S (some s) (c,0) t w := by
    apply P.g_beam
    rw [Block.minus_z,P.G_z]
    unfold w t θ
    fring
  have k : A.p (A.middle s) ∈ beam S (some s) (c,0) t w := by
    apply P.a_beam
    rw [Block.centre,P.normA,P.A_z]
  have l : O.p ∈ beam S (some s) (c,0) t w := by
    apply P.o_beam
    unfold w t θ
    linear_combination (norm := fring) P.front c s
  have g := four_sum G P.shape.cap i j k l (by rw [Block.lowY];decide)
    (by rw [Foot.y];decide) (by rw [Block.lowY,Foot.y];decide)
  change coreZ G s + coreZ A s + coord s O.p =
    sumZ G s + I t*(coreY G s+coreY A s+(O.p.2:D)-E 1) at g
  rw [add_comm (coreZ G s),add_comm (coreY G s)] at g
  unfold A G O t at g
  rw [P.y_centers,← map_sub,e_mul,sumZ_eq _ (P.normG _)] at g
  have f : Block.offset (c+s) 1 s = K c s := by simp [Block.offset,K]
  rw [f] at g
  rw [center,g]
  simp only [map_add]
  ring

end PairRows

end Cube27
