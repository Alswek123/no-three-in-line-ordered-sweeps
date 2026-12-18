import MaxLabels

namespace MCap
open Finset
variable {p q m : ℕ}

def Leads (p q s : ℕ) (v : Pt) : Prop :=
  (v.1 : ZMod p) ≠ 0 ∧ (q:ZMod p)*(v.2:ZMod p) = (s:ZMod p)*(v.1:ZMod p)

def Direction (p q s : ℕ) (v : Pt) : Prop :=
  ∃ (d : ℤ) (w : Pt), d ≠ 0 ∧ v = zoom d w ∧ Leads p q s w

lemma Direction.ne_zero {s : ℕ} {v : Pt} (h : Direction p q s v) : v ≠ 0 := by
  obtain ⟨d,w,hd,rfl,hx,_⟩ := h
  intro e
  have y : d*w.1 = 0 := congrArg Prod.fst e
  exact hx (by rw [(mul_eq_zero.mp y).resolve_left hd,Int.cast_zero])

lemma Direction.unique [Fact p.Prime] {s t : ℕ} {v u : Pt}
    (hs : Direction p q s v) (ht : Direction p q t u)
    (sl : s < p) (tl : t < p) (he : cross v u = 0) : s = t := by
  obtain ⟨a,x,ha,rfl,hx,ex⟩ := hs
  obtain ⟨b,y,hb,rfl,hy,ey⟩ := ht
  have hm : (a*b)*cross x y = 0 := by
    rw [← he]
    simp only [cross,zoom]
    ring
  have h0 := (mul_eq_zero.mp hm).resolve_left (mul_ne_zero ha hb)
  have eq : ((cross x y : ℤ) : ZMod p) = 0 := by rw [h0,Int.cast_zero]
  simp only [cross,Int.cast_sub,Int.cast_mul] at eq
  apply cast_inj sl tl
  apply mul_right_cancel₀ (mul_ne_zero hx hy)
  calc
    _ = (q:ZMod p)*x.2*y.1 := by rw [ex]; ring
    _ = (q:ZMod p)*y.2*x.1 := by rw [mul_assoc,← sub_eq_zero.mp eq]; ring
    _ = _ := by rw [ey]; ring

lemma leads_para [Fact p.Prime] (h : Good p q m) {x y : ℕ} {v u : Pt}
    (hx : x < p) (hy : y < p) (hne : x ≠ y)
    (vx : (v.1:ZMod p) = q * (x:ZMod p)) (vy : (v.2:ZMod p) = (x:ZMod p)^2)
    (ux : (u.1:ZMod p) = q * (y:ZMod p)) (uy : (u.2:ZMod p) = (y:ZMod p)^2) :
    Leads p q (x+y) (u-v) := by
  simp only [Leads,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,vx,vy,ux,uy,Nat.cast_add]
  constructor
  · rw [← mul_sub]
    exact mul_ne_zero h.unit (sub_ne_zero.mpr (fun e => hne (cast_inj hy hx e).symm))
  · ring

lemma lead_last {x y : ℕ} (hx : x < p) (hy : y < p) (hne : x ≠ y) (q : ℕ) :
    Leads p q (q*x%p + q*y%p) (lastPt p y - lastPt p x) := by
  simp only [Leads,lastPt,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,Int.cast_natCast,
    ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  exact ⟨sub_ne_zero.mpr (fun e => hne (cast_inj hy hx e).symm), by ring⟩

lemma lift_cast (p m t r : ℕ) : (liftR p m t r : ZMod p) = r := by
  unfold liftR
  split <;> simp

lemma site_cast (p q m : ℕ) (A : ℕ → Pt) (i : Label) :
    ((site p q m A i).1 : ZMod p) = q * (i.t:ZMod p) ∧
    ((site p q m A i).2 : ZMod p) = (i.t:ZMod p)^2 := by
  simp [site,offset,zoom,para]

lemma centre_cast (p q m : ℕ) (i : Label) :
    ((centre p q m i).1 : ZMod p) = q * (i.r:ZMod p) ∧
    ((centre p q m i).2 : ZMod p) = (i.r:ZMod p)^2 := by
  simp [centre,zoom,para,lift_cast]

theorem site_dir (h : Good p q m) (A : ℕ → Pt) {i j : Label}
    (hi : Valid p q m i) (hj : Valid p q m j) (ne : i ≠ j) :
    Direction p q (code p q i j) (site p q m A j - site p q m A i) := by
  letI : Fact p.Prime := ⟨h.prime⟩
  have mp := h.mp
  have thin := h.thin
  have pn : (p:ℤ) ≠ 0 := by exact_mod_cast h.prime.ne_zero
  unfold Valid at hi hj
  unfold code
  split
  · next nt =>
      refine ⟨1,_,one_ne_zero,show site p q m A j - site p q m A i =
          zoom 1 (site p q m A j - site p q m A i) by simp [zoom]; rfl,?_⟩
      exact leads_para h (by omega) (by omega) nt
        (site_cast _ _ _ _ _).1 (site_cast _ _ _ _ _).2
        (site_cast _ _ _ _ _).1 (site_cast _ _ _ _ _).2
  next e =>
    have ht := not_ne_iff.mp e
    have step : site p q m A j - site p q m A i =
        zoom p (centre p q m j - centre p q m i) := by
      apply Prod.ext <;> simp only [site,offset,zoom,Prod.fst_add,Prod.snd_add,
        Prod.fst_sub,Prod.snd_sub,ht] <;> ring
    split
    · next nr =>
        refine ⟨p,_,pn,step,?_⟩
        exact leads_para h (by omega) (by omega) nr
          (centre_cast _ _ _ _).1 (centre_cast _ _ _ _).2
          (centre_cast _ _ _ _).1 (centre_cast _ _ _ _).2
    next er =>
      have hr := not_ne_iff.mp er
      have nx : i.x ≠ j.x := fun ex => ne (Label.ext ht hr ex)
      refine ⟨(p:ℤ)^2,_,pow_ne_zero _ pn,?_,lead_last hi.2.2.2.1 hj.2.2.2.1 nx q⟩
      rw [step]
      apply Prod.ext <;> simp only [centre,zoom,Prod.fst_add,Prod.snd_add,Prod.fst_sub,
        Prod.snd_sub,ht,hr] <;> ring

lemma site_inj (h : Good p q m) (A : ℕ → Pt) {i j : Label}
    (hi : Valid p q m i) (hj : Valid p q m j) (e : site p q m A i = site p q m A j) :
    i = j := by
  by_contra ne
  exact (site_dir h A hi hj ne).ne_zero (sub_eq_zero.mpr e.symm)

theorem raw_cap (h : Good p q m) (A : ℕ → Pt) :
    Cap ((labels p q m).image (site p q m A)) := by
  letI : Fact p.Prime := ⟨h.prime⟩
  intro a ha b hb c hc ab ac bc e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  rw [mem_labels] at hi hj hk
  have ij : i ≠ j := mt (congrArg _) ab
  have ik : i ≠ k := mt (congrArg _) ac
  have jk : j ≠ k := mt (congrArg _) bc
  have e' : det (site p q m A j) (site p q m A i) (site p q m A k) = 0 := by
    rw [show ∀ x y z, det y x z = -det x y z from by
      intro x y z; simp only [det,cross,Prod.fst_sub,Prod.snd_sub]; ring,e,neg_zero]
  exact code_triple h hi hj hk jk
    ((site_dir h A hi hj ij).unique (site_dir h A hi hk ik) (code_lt h hi hj) (code_lt h hi hk) e)
    ((site_dir h A hj hi ij.symm).unique (site_dir h A hj hk jk)
      (code_lt h hj hi) (code_lt h hj hk) e')

end MCap
