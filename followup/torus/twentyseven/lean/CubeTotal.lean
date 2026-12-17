import CubeQuad

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

variable {m : ℕ} {c s δ : F}


theorem coreTotal (A : RowData S δ) (n : ∀ c, (A c).a=1)
    (v : ∑ c, (A c).P=1) (f : F → F → F) (k : ∀ c s, PairAt (A c) s (f c s)) :
    (∑ c, ∑ s, (A c).singleP s) =
      E ((∑ c, (A c).H) - (∑ c, ∑ s, s*f c s)) := by
  have p (c : F) : ∑ s, (A c).singleP s = 1 - E ((A c).N + (A c).H + ∑ s, s*f c s) :=
    (A c).weight (n c) (f c) (k c)
  simp_rw [p]
  rw [sum_sub_distrib,sum_const,card_univ,fCard,nsmul_eq_mul,Nat.cast_ofNat,mul_one,← e_one,
    e_sum,← map_sub,sum_add_distrib,sum_add_distrib]
  apply congrArg E
  simp only [Block.P,sum_sub_distrib] at v
  linear_combination (norm := fring) -v

theorem off_zero (c s : F) : off c 0 s = 0 := by simp [off]
theorem off_middle : (∑ c, ∑ s, off (c+s) 1 s) = 0 := by
  simp only [fsum]
  decide
theorem off_last : (∑ c, ∑ s, off (c-s) (-1) s) = 0 := by
  simp only [fsum]
  decide

namespace PairRows
variable (P : PairRows S)

theorem relation : P.Relation := by
  intro c s
  have g := E_inj (add_left_cancel ((P.quartet_a c s).symm.trans (P.quartet_g c s)))
  rw [P.Q_a_link,P.Q_g_link]
  unfold θ gz az ha hg ba bg at g
  unfold pa pg Block.P
  linear_combination (norm := fring) g

theorem total_a : (∑ c, ∑ s, coreZ (P.A c) s) = E (P.HA-P.moment) := by
  have g := coreTotal P.A P.normA (P.sum_pa P.relation)
    (fun c s => P.θ c s - 1) P.pairA
  have a (c : F) : ∑ s, s * (P.θ c s-1) = ∑ s, s * P.θ c s := by
    simp only [mul_sub,mul_one,sum_sub_distrib,sumF,sub_zero]
  simp_rw [a] at g
  simp only [coreZ,Block.coords,off_zero,zero_add]
  exact g

theorem total_g : (∑ c, ∑ s, coreZ (P.G (c+s)) s) = E (P.HG-P.moment) := by
  have g := coreTotal P.G P.normG (P.sum_pg P.relation) (fun d s => P.θ (d-s) s) P.pairG
  rw [← byD (fun c s => s * P.θ c s)] at g
  simp only [coreZ,Block.coords,sum_add_distrib,off_middle,zero_add]
  rw [byD' (fun d s => (P.G d).part s ((P.G d).middle s))]
  exact g

theorem total_o : (∑ c, ∑ s, coord s (P.O (c-s)).p) = E P.Xo := by
  let f (d s : F) : D := (tail (P.O d).p.1:D) - I s*(tail (P.O d).p.2:D)
  have g (c s : F) : coord s (P.O (c-s)).p = off (c-s) (-1) s + f (c-s) s := by
    rw [coord_eq (P.O _).pos]
    unfold f
    ring
  have k (d : F) : ∑ s, f d s = E (P.uo d) := by
    unfold f
    rw [sum_sub_distrib,← sum_mul,i_sum,zero_mul,sub_zero,sum_const,card_univ,fCard,
      nsmul_eq_mul,Nat.cast_ofNat,← e_cast]
    rfl
  simp only [g,sum_add_distrib,off_last,zero_add]
  rw [byE' f]
  simp_rw [k]
  rw [e_sum]
  rfl

theorem total_low : (∑ c, ∑ s, P.center c s) = E P.moment := by
  simp only [center,sum_add_distrib,P.total_a,P.total_g,P.total_o]
  rw [← map_add,← map_add]
  apply congrArg E
  linear_combination (norm := fring) P.total_front.1

theorem total_high : (∑ c, ∑ s, P.center c s) = E (1+P.moment) := by
  have n : (∑ _ : F, ∑ _ : F, (-1:D)) = 0 := by simp only [fsum];decide
  simp_rw [P.quartet_a]
  simp only [sum_add_distrib,n,zero_add,e_sum]
  apply congrArg E
  simp only [sum_add_distrib,sumField,← sum_mul,sumF,zero_mul,zero_add]
  exact P.weightedS

include P in
theorem contradiction : False := by
  have e := E_inj (P.total_low.symm.trans P.total_high)
  exact one_ne_zero (show (1:F)=0 by linear_combination -e)

end PairRows

theorem no_two (h : Shape S 3) : False := by
  obtain ⟨S',⟨P⟩⟩ := two_rows h
  exact P.contradiction

theorem upper (h : Cap 27 27 S) : S.card ≤ 20 := by
  by_contra! b
  obtain ⟨S',k,hk⟩ := normal (S:=S) ⟨h,b⟩
  rcases hk.range with rfl|rfl
  · exact no_one hk
  · exact no_two hk

end Cube27
