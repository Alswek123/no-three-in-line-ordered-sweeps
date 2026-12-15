import LargeDen

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

namespace Larger

variable {ι : Type*} [Fintype ι] {P : Pencil ι K} {B : Finset K}
variable {a : ℕ} {i j : ι} {w : K × K} {x : K}

namespace Pair
variable (Q : Pair P B a)

variable [IsAlgClosed K]

theorem u_square {q : ℕ} (hq : RangeQ a q) (hm : Fintype.card ι = q+1+a)
    {h : Bi K} (gh : Q.g = h^2) : ∃ v, Q.u = v^2 := by
  rcases square_or_odd Q.un with sq|⟨r,v,sr,hr,uv⟩
  · exact sq
  have nh : h ≠ 0 := fun e => Q.gn (by simp [gh,e])
  have hc := Q.cop.of_dvd_left (show h ∣ Q.g by rw [gh,sq];exact dvd_mul_right ..)
  have rd := degree_dvd (show r ∣ Q.u from ⟨_,uv⟩) Q.un
  have gd := Q.gd
  rw [gh,sq,td_mul nh nh] at gd
  have du := Q.ud
  obtain ⟨d,hd⟩ := radical_ex (mul_ne_zero Q.zn Q.un)
  let A := Q.hits (fun z => value z h = 0 ∧ value z Q.u = 0)
  let D := Q.hits (fun z => Thick z 2 d)
  let E := univ.filter (fun i => (r.eval (P.L.line i)).natDegree ≠ td r)
  have sub : Q.good ⊆ A ∪ D ∪ E := by
    intro i hi
    by_cases he : (r.eval (P.L.line i)).natDegree = td r
    · obtain ⟨x,hx⟩ := IsAlgClosed.exists_root _
        (natDegree_pos_iff_degree_pos.mp (hr.trans_eq he.symm)).ne'
      let w := P.mark i x
      have hw : i ∈ P.through w := P.through_iff.mpr rfl
      have ew : value w r = 0 := by rw [← on_path (z:=w) (b:=P.L.line i) rfl];exact hx
      have zu : value w Q.u = 0 := by rw [uv,map_mul,ew,zero_mul]
      apply mem_union_left
      by_cases eh : value w h = 0
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,w,hw,eh,zu⟩)
      have t := Q.vertex hi hw zu (by rw [gh,map_pow];exact pow_ne_zero _ eh)
      exact mem_union_right _ (mem_filter.mpr
        ⟨hi,w,hw,Q.den_singular gh uv sr hd ew (by omega)⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩)
  have h1 : A.card ≤ 2*(a+1)*(4*a) :=
    (Q.hit_common nh hc).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega))
  have h2 : 2*D.card ≤ 3*(4*a)*(4*a-1) := Q.hit_singular hd
  have h3 : E.card ≤ td r := drop_lines P.L r
  have hl := (card_le_card sub).trans (card_union_le ..)
  have h4 := card_union_le A D
  have := Q.count
  have h5 := Nat.mul_le_mul_left (3*(4*a)) (show 4*a-1 ≤ 4*a by omega)
  unfold RangeQ at hq
  exfalso
  nlinarith

end Pair

end Larger

end OddSecants
