import CyclicEightBound
import CyclicPencil
import CyclicDown

noncomputable section
open Finset
namespace CyclicTriples
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 1024

theorem no24 : ¬ ExistsGraph 24 := by
  rintro ⟨f,hf⟩
  let e := ZMod.chineseRemainder (by decide : Nat.Coprime 3 8)
  let v : ZMod 24 → ZMod 3 × ZMod 3 := fun i => ((e i).1,(e (f i)).1)
  let w : ZMod 24 → ZMod 8 × ZMod 8 := fun i => ((e i).2,(e (f i)).2)
  obtain ⟨l,hl⟩ := large_line v (r:=8) (by simp [ZMod.card]) (by rw [ZMod.card]; decide)
  have onLine : Safe (fun i : ↥(affThrough v l) => w i.val) := by
    intro i j k ij ik jk he
    have mem (a : ↥(affThrough v l)) : intercept l.1 (v a.val) = l.2 :=
      mem_aff.mp a.property
    have hi := det_line (v:=v) (l:=l) (mem i) (mem j) (mem k)
    apply hf i.val j.val k.val (fun eq => ij (Subtype.ext eq))
      (fun eq => ik (Subtype.ext eq)) (fun eq => jk (Subtype.ext eq))
    apply e.injective
    simp only [det,map_sub,map_mul,map_zero]
    exact Prod.ext hi he
  have hn := Eight.bound onLine
  rw [Fintype.card_coe] at hn
  exact (not_le.mpr hl) hn

end CyclicTriples
