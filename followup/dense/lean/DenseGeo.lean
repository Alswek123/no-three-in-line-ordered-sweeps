import DenseBase
import DenseGeoResidue

/-! Non-collinearity of the lattice construction, by the pattern of the
three small parameters. Repeated levels allow cancellation of P in ℤ
before reducing the remaining factor in ZMod P. -/
namespace Dense
open Finset
namespace Geo
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {P q x y z t u v : ℕ} [Fact P.Prime]

lemma one_level (hx : x < P) (hy : y < P) (hz : z < P)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (q t : ℕ) :
    det (pt P q x t) (pt P q y t) (pt P q z t) ≠ 0 := by
  let D : ℤ := ((y:ℤ)-x)*((↑(z^2%P):ℤ)-↑(x^2%P)) -
    ((↑(y^2%P):ℤ)-↑(x^2%P))*((z:ℤ)-x)
  have e : det (pt P q x t) (pt P q y t) (pt P q z t) = (P:ℤ)^2 * D := by
    simp only [det,pt,D,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    ring
  have pn : (P:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : P.Prime).ne_zero
  rw [e]
  apply mul_ne_zero (pow_ne_zero _ pn)
  intro h
  have a : (D : ZMod P) = 0 := by rw [h,Int.cast_zero]
  apply parabola hx hy hz hxy hxz hyz
  simpa only [D,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_mod,Nat.cast_pow] using a

lemma repeated_level (h : 4*q < P) (hx : x ∈ xs P q) (hy : y ∈ xs P q)
    (ht : t ≤ q) (hu : u ≤ q) (hxy : x ≠ y) (htu : t ≠ u) (z : ℕ) :
    det (pt P q x t) (pt P q y t) (pt P q z u) ≠ 0 := by
  let D : ℤ := ((y:ℤ)-x)*(((pt P q z u).2:ℤ)-(pt P q x t).2) -
    ((↑(y^2%P):ℤ)-↑(x^2%P))*(((pt P q z u).1:ℤ)-(pt P q x t).1)
  have e : det (pt P q x t) (pt P q y t) (pt P q z u) = (P:ℤ) * D := by
    simp only [det,pt,D,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    ring
  have pn : (P:ℤ) ≠ 0 := by exact_mod_cast (Fact.out : P.Prime).ne_zero
  rw [e]
  apply mul_ne_zero pn
  intro eq
  have a : (D : ZMod P) = 0 := by rw [eq,Int.cast_zero]
  obtain ⟨hx',hx''⟩ := mem_filter.mp hx
  obtain ⟨hy',hy''⟩ := mem_filter.mp hy
  apply two_levels h (mem_range.mp hx') (mem_range.mp hy') hx'' hy'' ht hu hxy htu
  simpa only [D,pt,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_self,zero_mul,zero_add,ZMod.natCast_mod,Nat.cast_pow,mul_sub] using a

lemma distinct_levels (hq : 0 < q) (h : 4*q < P)
    (ht : t ≤ q) (hu : u ≤ q) (hv : v ≤ q)
    (htu : t ≠ u) (htv : t ≠ v) (huv : u ≠ v) (x y z : ℕ) :
    det (pt P q x t) (pt P q y u) (pt P q z v) ≠ 0 := by
  have nq : (q:ZMod P) ≠ 0 := by
    simpa only [Nat.cast_zero] using
      (cast_ne (by omega : q < P) (by omega : 0 < P) hq.ne')
  intro eq
  have a : ((det (pt P q x t) (pt P q y u) (pt P q z v) : ℤ) : ZMod P) = 0 := by
    rw [eq,Int.cast_zero]
  apply mul_ne_zero nq (parabola (by omega : t < P) (by omega : u < P) (by omega : v < P)
    htu htv huv)
  simp only [det,pt,Int.cast_sub,Int.cast_add,Int.cast_pow,Int.cast_mul,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_self,zero_mul,zero_add,Nat.cast_pow] at a
  rw [←a]
  ring

lemma cyclic (a b c : ℕ × ℕ) : det a b c = det b c a := by
  unfold det
  ring

end Geo

theorem pts_cap {P q : ℕ} (hp : P.Prime) (hq : 0 < q) (h : 4*q < P) : Cap (pts P q) := by
  letI : Fact P.Prime := ⟨hp⟩
  intro a ha b hb c hc ab ac bc
  obtain ⟨⟨x,t⟩,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨y,u⟩,hy,rfl⟩ := mem_image.mp hb
  obtain ⟨⟨z,v⟩,hz,rfl⟩ := mem_image.mp hc
  obtain ⟨hx,ht⟩ := mem_product.mp hx
  obtain ⟨hy,hu⟩ := mem_product.mp hy
  obtain ⟨hz,hv⟩ := mem_product.mp hz
  have ht' : t ≤ q := (mem_Icc.mp ht).2
  have hu' : u ≤ q := (mem_Icc.mp hu).2
  have hv' : v ≤ q := (mem_Icc.mp hv).2
  by_cases tu : t = u
  · subst u
    have xy : x ≠ y := by rintro rfl; exact ab rfl
    by_cases tv : t = v
    · subst v
      have xz : x ≠ z := by rintro rfl; exact ac rfl
      have yz : y ≠ z := by rintro rfl; exact bc rfl
      exact Geo.one_level (mem_range.mp (mem_filter.mp hx).1) (mem_range.mp (mem_filter.mp hy).1)
        (mem_range.mp (mem_filter.mp hz).1) xy xz yz q t
    · exact Geo.repeated_level h hx hy ht' hv' xy tv z
  by_cases uv : u = v
  · subst v
    have yz : y ≠ z := by rintro rfl; exact bc rfl
    rw [Geo.cyclic]
    exact Geo.repeated_level h hy hz hu' ht' yz (Ne.symm tu) x
  by_cases tv : t = v
  · subst v
    have zx : z ≠ x := by rintro rfl; exact ac rfl
    rw [Geo.cyclic,Geo.cyclic]
    exact Geo.repeated_level h hz hx ht' hu' zx tu y
  exact Geo.distinct_levels hq h ht' hu' hv' tu tv uv x y z

end Dense
