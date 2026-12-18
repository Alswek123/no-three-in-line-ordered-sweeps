import ArcReserve

namespace ArcColour
open Finset
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open scoped Classical
noncomputable section
variable {I C : Type} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]
variable (E : I → I → I → Prop) (L : I → Finset C) (d : C)

lemma clash_card {s : Finset I} {v i j : I} (n : i ≠ j) :
    (clash E L d s v (i,j)).card ≤ (configs E L d (s.erase i)).card := by
  apply card_le_card_of_injOn (fun z => Function.update z.1 i d)
  · intro z hz
    exact restrict_config E L d (mem_product.mp (mem_filter.mp hz).1).1 i
  · rintro ⟨f,x⟩ u ⟨g,y⟩ w h
    obtain ⟨_,a,b⟩ := mem_filter.mp u
    obtain ⟨_,c,e⟩ := mem_filter.mp w
    change f i = x at a
    change f j = x at b
    change g i = y at c
    change g j = y at e
    change Function.update f i d = Function.update g i d at h
    have t : x = y := by
      have h' := congrFun h j
      rw [Function.update_of_ne n.symm,Function.update_of_ne n.symm,b,e] at h'
      exact h'
    refine Prod.ext (funext fun k => ?_) t
    by_cases q : k = i
    · subst k
      exact a.trans (t.trans c.symm)
    · simpa only [Function.update_of_ne q] using congrFun h k

lemma extend_inj {s : Finset I} {v : I} (hv : v ∉ s) :
    Set.InjOn (extend v) (↑(seeds E L d s v) : Set ((I → C) × C)) := by
  rintro ⟨f,x⟩ u ⟨g,y⟩ w h
  obtain ⟨_,a⟩ := (config_iff E L d).mp (mem_product.mp u).1
  obtain ⟨_,b⟩ := (config_iff E L d).mp (mem_product.mp w).1
  change Function.update f v x = Function.update g v y at h
  refine Prod.ext (funext fun k => ?_) ?_
  · by_cases q : k = v
    · subst k; exact (a v hv).trans (b v hv).symm
    · simpa only [Function.update_of_ne q] using congrFun h k
  · simpa using congrFun h v

lemma no_clash {s : Finset I} {v i j : I} {z : (I → C) × C}
    (h : z ∈ seeds E L d s v \ forbidden E L d s v)
    (hi : i ∈ s) (hj : j ∈ s) (e : E v i j)
    (a : z.1 i = z.2) (b : z.1 j = z.2) : False := by
  obtain ⟨u,w⟩ := mem_sdiff.mp h
  apply w
  exact mem_biUnion.mpr ⟨(i,j),(links_iff E).mpr ⟨⟨hi,hj⟩,e⟩,mem_filter.mpr ⟨u,a,b⟩⟩

lemma extend_config (rot : Rotate E) (dif : Distinct E) {s : Finset I} {v : I}
    {z : (I → C) × C} (hz : z ∈ seeds E L d s v \ forbidden E L d s v) :
    extend v z ∈ configs E L d (insert v s) := by
  obtain ⟨u,w⟩ := mem_product.mp (mem_sdiff.mp hz).1
  obtain ⟨⟨a,b⟩,h⟩ := (config_iff E L d).mp u
  refine (config_iff E L d).mpr ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    by_cases q : i = v
    · subst i; simpa [extend] using w
    · rw [extend,Function.update_of_ne q]
      exact a i ((mem_insert.mp hi).resolve_left q)
  · intro i hi j hj k hk e x y
    obtain ⟨ij,ik,jk⟩ := dif i j k e
    simp only [extend] at x y
    by_cases iv : i = v
    · subst i
      rw [Function.update_self,Function.update_of_ne ij.symm] at x
      rw [Function.update_self,Function.update_of_ne ik.symm] at y
      exact no_clash E L d hz ((mem_insert.mp hj).resolve_left ij.symm)
        ((mem_insert.mp hk).resolve_left ik.symm) e x.symm y.symm
    have is' := (mem_insert.mp hi).resolve_left iv
    by_cases jv : j = v
    · subst j
      rw [Function.update_of_ne iv,Function.update_self] at x
      rw [Function.update_of_ne iv,Function.update_of_ne jk.symm] at y
      exact no_clash E L d hz ((mem_insert.mp hk).resolve_left jk.symm)
        is' (rot i v k e) (y.symm.trans x) x
    have js' := (mem_insert.mp hj).resolve_left jv
    rw [Function.update_of_ne iv,Function.update_of_ne jv] at x
    by_cases kv : k = v
    · subst k
      rw [Function.update_of_ne iv,Function.update_self] at y
      exact no_clash E L d hz is' js' (rot j v i (rot i j v e)) y (x.symm.trans y)
    rw [Function.update_of_ne iv,Function.update_of_ne kv] at y
    exact b i is' j js' k ((mem_insert.mp hk).resolve_left kv) e x y
  · intro i hi
    have q := mt (fun e => mem_insert.mpr (Or.inl e)) hi
    rw [extend,Function.update_of_ne q]
    exact h i (fun t => hi (mem_insert_of_mem t))

end
end ArcColour
