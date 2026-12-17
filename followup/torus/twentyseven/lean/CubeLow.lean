import CubeCross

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

def ha (c : F) := (P.A c).H
def hg (d : F) := (P.G d).H
def ba (c : F) := (P.A c).b
def bg (d : F) := (P.G d).b
def uo (e : F) := (P.O e).fx
def vo (e : F) := (P.O e).fy
def pa (c : F) := (P.A c).P
def pg (d : F) := (P.G d).P
def HA := ∑ c, P.ha c
def HG := ∑ d, P.hg d
def BA := ∑ c, P.ba c
def BG := ∑ d, P.bg d
def Xo := ∑ e, P.uo e
def Vo := ∑ e, P.vo e
def UA := ∑ c, c * P.ba c
def UG := ∑ d, d * P.bg d
def Uo := ∑ e, e * P.vo e

def az (c s : F) := P.ha c - s*P.ba c - s^2
def gz (c s : F) := K c s + P.hg (c+s) - s*P.bg (c+s) - s^2
def oz (c s : F) := Jm c s + P.uo (c-s) - s*P.vo (c-s)
def θ (c s : F) := P.gz c s - P.az c s - 1
theorem A_z (c s : F) : (P.A c).dblZ s = P.az c s := by
  rw [d_zero,P.normA]
  unfold az ha ba
  ring
theorem G_z (c s : F) : (P.G (c+s)).dblZ s = P.gz c s := by
  simp only [Block.dblZ,Block.doubleZ,Block.offset, gz,hg,bg,K,P.normG,r_one,mul_one]
  ring
theorem O_z (c s : F) : (P.O (c-s)).oz s = P.oz c s := (P.O _).low s
theorem front (c s : F) : P.az c s + P.gz c s + P.oz c s = 1 := by
  rw [← P.A_z,← P.G_z,← P.O_z]
  exact (low_rule (P.A c) (P.G (c+s)) (P.O (c-s)) P.shape).2.trans (P.normA _)

theorem pairA (c s : F) : PairAt (P.A c) s (P.θ c s - 1) := by
  have h := theta_a (P.A c) (P.G (c+s)) P.shape.cap
  rw [P.G_z,P.A_z,P.normG] at h
  rwa [show P.θ c s - 1 = P.gz c s - P.az c s + 1 by unfold θ;fring]
theorem pairG (d s : F) : PairAt (P.G d) s (P.θ (d-s) s) := by
  suffices h : ∀ c, PairAt (P.G (c+s)) s (P.θ c s) by
    have g := h (d-s)
    have k := sub_add_cancel d s
    exact (congrArg (fun x => PairAt (P.G x) s (P.θ (d-s) s)) k).mp g
  intro c
  have h := theta_b (P.A c) (P.G (c+s)) P.shape.cap
  rw [P.G_z,P.A_z,P.normA] at h
  exact h

theorem total_front : P.HA+P.HG+P.Xo = 0 ∧ P.BA+P.BG+P.Vo = 0 := by
  have g (s : F) : P.HA+P.HG+P.Xo - s*(P.BA+P.BG+P.Vo) = 0 := by
    have e := sum_congr (rfl : (univ:Finset F) = univ) (fun c _ => P.front c s)
    simp only [az,gz,oz,sum_add_distrib,sum_sub_distrib,← mul_sum,sumField,kc,jc,movePlus,
      moveMinus] at e
    unfold HA HG Xo BA BG Vo
    linear_combination e
  exact ⟨by simpa using g 0,by linear_combination g 0-g 1⟩

theorem along_A (c : F) :
    2+P.HG-P.UG+P.Xo+P.Uo+c*(1+P.BG-P.Vo) = 0 := by
  have k := sum_congr (rfl : (univ:Finset F) = univ) (fun s _ => P.front c s)
  simp only [az,gz,oz,sum_add_distrib,sum_sub_distrib,addMoment,subMoment,← sum_mul,
    sumField,ks,js,plusSum,minusSum,sumF,sumF2] at k
  unfold HG UG Xo Uo BG Vo
  linear_combination (norm := fring) k

theorem along_G (d : F) :
    2+P.HA+P.UA+P.Xo-P.Uo+d*(1-P.BA+P.Vo) = 0 := by
  have k := sum_congr (rfl : (univ:Finset F) = univ) (fun s _ => P.front (d-s) s)
  have i (s : F) : d-s-s = d+s := by fring
  simp only [az,gz,oz,sub_add_cancel,i,sum_add_distrib,sum_sub_distrib,addMoment,subMoment,
    ← sum_mul,sumField,kd,jd,plusSum,minusSum,sumF,sumF2] at k
  unfold HA UA Xo Uo BA Vo
  linear_combination (norm := fring) k

theorem sum_ba : P.BA = P.Vo+1 := by linear_combination P.along_G 0 - P.along_G 1
theorem sum_bg : P.BG = P.Vo-1 := by linear_combination P.along_A 1 - P.along_A 0
theorem aux_a : P.UA = 1+P.HG+P.Uo := by
  linear_combination (norm := fring) P.along_G 0 - P.total_front.1
theorem aux_g : P.UG = -1-P.HA+P.Uo := by
  linear_combination (norm := fring) P.total_front.1 - P.along_A 0

def QA (c : F) := ∑ s, P.θ c s
def QG (d : F) := ∑ s, P.θ (d-s) s
def QO (e : F) := ∑ s, P.θ (e+s) s

theorem Q_a (c : F) : P.QA c = P.HG-P.UG+c*P.BA := by
  simp only [QA,θ,az,gz,sum_add_distrib,sum_sub_distrib,addMoment,← sum_mul,
    sumField,ks,plusSum,sumF,sumF2]
  rw [P.sum_ba]
  have h := P.sum_bg
  unfold BG at h
  unfold HG UG
  linear_combination (norm := fring) c*h

theorem Q_g (d : F) : P.QG d = -P.HA-P.UA+d*P.BG := by
  have i (s : F) : d-s-s = d+s := by fring
  simp only [QG,θ,az,gz,sub_add_cancel,i,sum_add_distrib,sum_sub_distrib,subMoment,
    ← sum_mul,sumField,kd,minusSum,sumF,sumF2]
  rw [P.sum_bg]
  have h := P.sum_ba
  unfold BA at h
  unfold HA UA
  linear_combination (norm := fring) d*h

theorem Q_o (e : F) : P.QO e = P.HG-P.HA+P.UA+P.UG+e*P.Vo := by
  have i (s : F) : e+s+s = e-s := by fring
  simp only [QO,θ,az,gz,i,sum_add_distrib,sum_sub_distrib,subMoment,addMoment,
    sumField,ke,minusSum,plusSum,sumF2]
  have h := P.total_front.2
  unfold BA BG at h
  unfold HA HG UA UG
  linear_combination -e*h

theorem Q_a_link (c : F) : P.QA c = (P.A c).b + (P.A c).g := by
  have e := (P.A c).step_sum (fun s => P.θ c s-1) (P.pairA c)
  rw [sum_sub_distrib,sumField,sub_zero,P.normA,one_mul] at e
  exact e
theorem Q_g_link (d : F) : P.QG d = (P.G d).b + (P.G d).g := by
  have e := (P.G d).step_sum (fun s => P.θ (d-s) s) (P.pairG d)
  rw [P.normG,one_mul] at e
  exact e
end PairRows

end Cube27
