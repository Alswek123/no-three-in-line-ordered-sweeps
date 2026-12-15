import TinyClean

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

open scoped symmDiff
open Larger
namespace Small
variable {F : Type*} [Field F] [Fintype F] {p l x y : PG F}
variable {S C R : Finset (PG F)}

variable {f : F → F} {g i j k m n t b : F}

theorem one_clean (ht : (2:F) ≠ 0) (sz : S.card = Fintype.card F+2)
    (hc : clean S p) {a b c d e u v : PG F} (uv : u ≠ v)
    (ab : a ≠ b) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e)
    (ha : Solo S u a) (hb : Solo S u b)
    (hc' : Solo S v c) (hd : Solo S v d) (he : Solo S v e) : False := by
  obtain ⟨z,hz,hz'⟩ := meet uv
  have ne : p ≠ z := by
    rintro rfl
    have := hc.2 u hz
    rw [ha.2.1] at this
    omega
  obtain ⟨T,r,s⟩ := axes_map ne
  obtain ⟨l,hl⟩ := Finite.surjective_of_injective T.pullback.act_inj u
  obtain ⟨k,hk⟩ := Finite.surjective_of_injective T.pullback.act_inj v
  have vh := hc.move T
  rw [r] at vh
  have a0 := ha.move T hl
  have c0 := hc'.move T hk
  have b0 := hb.move T hl
  have d0 := hd.move T hk
  have e0 := he.move T hk
  have u' := a0.2.1.ge
  have v' := c0.2.1.ge
  obtain ⟨f,g,sf⟩ := as_graph vh (by rw [card_image_of_injective _ T.act_inj,sz])
  obtain ⟨B,rfl⟩ := horizontal vh u' (by rw [← s,← T.inc,hl];exact hz)
  obtain ⟨D,rfl⟩ := horizontal vh v' (by rw [← s,← T.inc,hk];exact hz')
  have hBD : B ≠ D := by intro t;subst D; exact uv (hl.symm.trans hk)
  have nk : line 0 B ≠ line 0 D := fun h => uv (hl.symm.trans ((congrArg _ h).trans hk))
  rw [sf] at a0 b0 c0 d0 e0 u' v'
  obtain ⟨i,ia,fi,si⟩ := solo_zero a0 (a0.elsewhere v' nk)
  obtain ⟨j,jb,fj,sj⟩ := solo_zero b0 (b0.elsewhere v' nk)
  obtain ⟨x,xc,fx,sx⟩ := solo_zero c0 (c0.elsewhere u' nk.symm)
  obtain ⟨y,yd,fy,sy⟩ := solo_zero d0 (d0.elsewhere u' nk.symm)
  obtain ⟨w,we,fw,sw⟩ := solo_zero e0 (e0.elsewhere u' nk.symm)
  have ij : i ≠ j := fun q => T.act_inj.ne ab (by rw [ia,jb,q])
  have xy : x ≠ y := fun q => T.act_inj.ne cd (by rw [xc,yd,q])
  have xw : x ≠ w := fun q => T.act_inj.ne ce (by rw [xc,we,q])
  have h := parallel_limit ht hBD ij si sj fi fj xy sx sy fx fy
  have g' := parallel_limit ht hBD ij si sj fi fj xw sx sw fx fw
  exact T.act_inj.ne de (by rw [yd,we,add_left_cancel (h.symm.trans g')])

end Small

end OddSecants
