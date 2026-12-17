import CubeLow

noncomputable section
open Finset TorusSix
open scoped Classical
namespace Cube27
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024

variable {p q r : Pt} {S : Board} {d : J} {a b : V} {x y t k : F}

variable {m : ℕ} {c s δ : F}

namespace PairRows
variable (P : PairRows S)

def subtotal (c s : F) := P.ba c + P.bg (c+s) + P.vo (c-s)
def subtotalS (c s : F) := P.subtotal c s + s
def moment := ∑ c, ∑ s, s * P.θ c s

theorem weighted : (∑ c, ∑ s, P.θ c s*P.subtotal c s) = 1 := by
  have A : ∑ c, ∑ s, P.θ c s * P.ba c = (P.HG-P.UG)*P.BA + P.BA*P.UA := by
    simp_rw [← sum_mul,show ∀ c, (∑ s, P.θ c s)=P.QA c from fun _ => rfl,P.Q_a,add_mul,show ∀ c, c*P.BA*P.ba c=P.BA*(c*P.ba c) by intro c;ring,
      sum_add_distrib,← mul_sum]
    rfl
  have G : ∑ c, ∑ s, P.θ c s * P.bg (c+s) = (-P.HA-P.UA)*P.BG + P.BG*P.UG := by
    rw [byD]
    simp only [sub_add_cancel,← sum_mul,show ∀ d, (∑ s, P.θ (d-s) s)=P.QG d from fun _ => rfl,P.Q_g,add_mul,
      show ∀ c, c*P.BG*P.bg c=P.BG*(c*P.bg c) by intro c;ring,sum_add_distrib,← mul_sum]
    rfl
  have O : ∑ c, ∑ s, P.θ c s * P.vo (c-s) =
      (P.HG-P.HA+P.UA+P.UG)*P.Vo + P.Vo*P.Uo := by
    rw [byE]
    simp only [add_sub_cancel_right,← sum_mul,show ∀ e, (∑ s, P.θ (e+s) s)=P.QO e from fun _ => rfl,P.Q_o,
      show ∀ c, (P.HG-P.HA+P.UA+P.UG+c*P.Vo)*P.vo c =
          (P.HG-P.HA+P.UA+P.UG)*P.vo c + P.Vo*(c*P.vo c) by intro c;ring,
      sum_add_distrib,← mul_sum]
    rfl
  simp only [subtotal,mul_add,sum_add_distrib]
  rw [A,G,O,P.sum_ba,P.sum_bg,P.aux_a,P.aux_g]
  fring

theorem weightedS : (∑ c, ∑ s, P.θ c s * P.subtotalS c s) = 1 + P.moment := by
  simp only [subtotalS,mul_add,sum_add_distrib,P.weighted]
  unfold moment
  simp only [mul_comm]

def Relation : Prop := ∀ c s,
  P.pa c - P.pg (c+s) + s*(P.QA c - P.QG (c+s)) + 1 + P.subtotalS c s = 0

theorem sum_pa (h : P.Relation) : ∑ c, P.pa c = 1 := by
  have e := sum_congr (rfl : (univ:Finset F) = univ) (fun s _ => h (0-s) s)
  have k (s : F) : 0-s-s = 0+s := by fring
  simp only [subtotalS,subtotal,sub_add_cancel,k,P.Q_a,P.Q_g,
    sum_add_distrib,sum_sub_distrib,minusSum,plusSum,sumField,sumF] at e
  have v : (∑ s, s*(P.HG-P.UG+(0-s)*P.BA-(-P.HA-P.UA+0*P.BG))) = P.BA := by
    rw [fsum]
    fring
  rw [v] at e
  change (∑ c, P.pa c) - 0 + P.BA + 0 + (P.BA+0+P.Vo+0) = 0 at e
  rw [P.sum_ba] at e
  linear_combination (norm := fring) e

theorem sum_pg (h : P.Relation) : ∑ c, P.pg c = 1 := by
  have e := sum_congr (rfl : (univ:Finset F) = univ) (fun s _ => h 0 s)
  simp only [subtotalS,subtotal,P.Q_a,P.Q_g,sum_add_distrib,sum_sub_distrib,minusSum,plusSum,
    sumField,sumF] at e
  have v : (∑ s, s*(P.HG-P.UG+0*P.BA-(-P.HA-P.UA+(0+s)*P.BG))) = P.BG := by
    rw [fsum]
    fring
  rw [v] at e
  change 0 - (∑ c, P.pg c) + P.BG + 0 + (0+P.BG+P.Vo+0) = 0 at e
  rw [P.sum_bg] at e
  linear_combination (norm := fring) -e
end PairRows

end Cube27
