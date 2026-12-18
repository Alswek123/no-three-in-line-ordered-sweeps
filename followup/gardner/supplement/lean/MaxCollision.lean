import MaxParseval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace MCap
open Finset
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def nz (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := univ.erase 0

lemma mem_nz {x : ZMod p} : x ∈ nz p ↔ x ≠ 0 := by simp [nz]
@[simp] lemma card_nz : (nz p).card = p-1 := by
  simp [nz,card_erase_of_mem,ZMod.card]

def hyper (x : ZMod p) : Plane p := (x,x⁻¹)

lemma inverse_collision {x y u v : ZMod p} (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (a : x+y = u+v) (b : x⁻¹+y⁻¹ = u⁻¹+v⁻¹) :
    (y = -x ∧ v = -u) ∨ (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
  by_cases e : x+y = 0
  · left
    exact ⟨eq_neg_of_add_eq_zero_right e,eq_neg_of_add_eq_zero_right (a.symm.trans e)⟩
  right
  have aux (r s : ZMod p) (hr : r ≠ 0) (hs : s ≠ 0) : r⁻¹+s⁻¹ = (r+s)/(r*s) := by
    field_simp
    ring
  rw [aux x y hx hy,aux u v hu hv,← a,
      div_eq_div_iff (mul_ne_zero hx hy) (mul_ne_zero hu hv)] at b
  have d := mul_left_cancel₀ e b
  have e' : (u-x)*(u-y) = 0 := by linear_combination -u*a-d
  rcases mul_eq_zero.mp e' with g|g
  · have f := sub_eq_zero.mp g
    exact Or.inl ⟨f,by rw [f] at a; exact (add_left_cancel a).symm⟩
  · have f := sub_eq_zero.mp g
    exact Or.inr ⟨f,by rw [f,add_comm x y] at a; exact (add_left_cancel a).symm⟩

lemma hyper_collisions :
    (collisions (nz p ×ˢ nz p) (pairSum hyper)).card ≤ 3*p^2 := by
  let U : Finset (Plane p) := univ
  let A := U.image (fun i => ((i.1,-i.1),(i.2,-i.2)))
  let B := U.image (fun i => (i,i))
  let C := U.image (fun i => (i,(i.2,i.1)))
  have sub : collisions (nz p ×ˢ nz p) (pairSum hyper) ⊆ A ∪ B ∪ C := by
    rintro ⟨⟨x,y⟩,⟨u,v⟩⟩ h
    simp only [collisions,mem_filter,mem_product,pairSum,hyper,Prod.ext_iff,
      Prod.fst_add,Prod.snd_add] at h
    obtain ⟨⟨⟨hx,hy⟩,⟨hu,hv⟩⟩,a,b⟩ := h
    rw [mem_union,mem_union]
    rcases inverse_collision (mem_nz.mp hx) (mem_nz.mp hy) (mem_nz.mp hu) (mem_nz.mp hv)
      a b with ⟨rfl,rfl⟩|⟨f,g⟩|⟨f,g⟩
    · exact Or.inl (Or.inl (mem_image.mpr ⟨(x,u),mem_univ _,rfl⟩))
    · rw [f,g]
      exact Or.inl (Or.inr (mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩))
    · rw [f,g]
      exact Or.inr (mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)
  have c : U.card = p^2 := by simp [U,Plane,Fintype.card_prod,ZMod.card,sq]
  have ca : A.card ≤ U.card := card_image_le
  have cb : B.card ≤ U.card := card_image_le
  have cc : C.card ≤ U.card := card_image_le
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by
    have := card_union_le A B
    omega))

theorem hyper_fourth : (∑ a, ‖hat (nz p) hyper a‖^4) ≤ 3*(p:ℝ)^4 := by
  rw [fourth_moment]
  have c : ((collisions (nz p ×ˢ nz p) (pairSum hyper)).card:ℝ) ≤ 3*(p:ℝ)^2 := by
    exact_mod_cast hyper_collisions (p:=p)
  exact (mul_le_mul_of_nonneg_left c (sq_nonneg _)).trans (by ring_nf; exact le_rfl)

end
end MCap
