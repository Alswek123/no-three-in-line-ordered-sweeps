import Optimum

/-!
An elementary error bound for any nonempty polygon cut out by four pairs
of parallel lines. The coordinate bands may be relaxed by A and the
sum and difference bands by B. In sup norm, A+B always suffices.
-/
namespace Board
noncomputable section

private theorem pin {l h x w : ℝ} (s : l ≤ h) (t : 0 ≤ w)
    (a : l ≤ x+w) (b : x-w ≤ h) :
    ∃ z : ℝ, l ≤ z ∧ z ≤ h ∧ x-w ≤ z ∧ z ≤ x+w := by
  exact ⟨max l (x-w), le_max_left _ _,max_le s b, le_max_right _ _,
    max_le a (by linarith)⟩

theorem repair_rectangle {x y a b c d e f g h A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (witness : ∃ u v : ℝ, a ≤ u ∧ u ≤ b ∧ c ≤ v ∧ v ≤ d ∧ e ≤ u+v ∧
      u+v ≤ f ∧ g ≤ u-v ∧ u-v ≤ h)
    (a1 : a ≤ x+A) (a2 : x-A ≤ b) (a3 : c ≤ y+A) (a4 : y-A ≤ d)
    (b1 : e ≤ x+y+B) (b2 : x+y-B ≤ f) (b3 : g ≤ x-y+B) (b4 : x-y-B ≤ h) :
    ∃ u v : ℝ, (a ≤ u ∧ u ≤ b ∧ c ≤ v ∧ v ≤ d ∧ e ≤ u+v ∧ u+v ≤ f ∧
      g ≤ u-v ∧ u-v ≤ h) ∧ |u-x| ≤ A+B ∧ |v-y| ≤ A+B := by
  obtain ⟨r,s,h1,h2,h3,h4,h5,h6,h7,h8⟩ := witness
  -- Project onto the first axis, then clamp x to the projection.
  let lo := max (max a (c+g)) (max (e-d) ((e+g)/2))
  let hi := min (min b (f-c)) (min (d+h) ((f+h)/2))
  have U : lo ≤ r := by
    unfold lo
    simp only [max_le_iff]
    constructor <;> constructor <;> linarith only [h1,h3,h4,h5,h7]
  have V : r ≤ hi := by
    unfold hi
    simp only [le_min_iff]
    constructor <;> constructor <;> linarith only [h2,h3,h4,h6,h8]
  have P : lo ≤ x+(A+B) := by
    unfold lo
    simp only [max_le_iff]
    constructor <;> constructor <;> linarith only [a1,a3,a4,b1,b3,hA,hB]
  have Q : x-(A+B) ≤ hi := by
    unfold hi
    simp only [le_min_iff]
    constructor <;> constructor <;> linarith only [a2,a3,a4,b2,b4,hA,hB]
  let u := max lo (min hi x)
  have cl (t : ℝ) (a : t ≤ hi) (b : t ≤ x) : t ≤ u :=
    le_trans (le_min a b) (le_max_right _ _)
  have cu (t : ℝ) (a : lo ≤ t) (b : x ≤ t) : u ≤ t :=
    max_le a (le_trans (min_le_right _ _) b)
  have ul : lo ≤ u := le_max_left _ _
  have uh : u ≤ hi := max_le (U.trans V) (min_le_left _ _)
  have Ux := cl _ Q (by linarith only [hA,hB])
  have Xu := cu _ P (by linarith only [hA,hB])
  -- The other two pairs also constrain the projection on the second axis.
  have ys : (e-h)/2-B ≤ y := by linarith only [b1,b4]
  have yt : y ≤ (f-g)/2+B := by linarith only [b2,b3]
  have R : e-y-(A+B) ≤ u := by
    apply cl _ _ (by linarith only [b1,hA])
    unfold hi
    simp only [le_min_iff]
    exact ⟨⟨by linarith only [a2,b1],by linarith only [a3,h5,h6,hB]⟩,
      by linarith only [h4,h5,h8,ys,hA],by linarith only [ys,h5,h6,hA]⟩
  have S : u ≤ f-y+(A+B) := by
    apply cu _ _ (by linarith only [b2,hA])
    unfold lo
    simp only [max_le_iff]
    exact ⟨⟨by linarith only [a1,b2],by linarith only [h3,h6,h7,yt,hA]⟩,
      by linarith only [a4,h5,h6,hB],by linarith only [yt,h5,h6,hA]⟩
  have T : g+y-(A+B) ≤ u := by
    apply cl _ _ (by linarith only [b3,hA])
    unfold hi
    simp only [le_min_iff]
    exact ⟨⟨by linarith only [a2,b3],by linarith only [h3,h6,h7,yt,hA]⟩,
      by linarith only [a4,h7,h8,hB],by linarith only [yt,h7,h8,hA]⟩
  have W : u ≤ h+y+(A+B) := by
    apply cu _ _ (by linarith only [b4,hA])
    unfold lo
    simp only [max_le_iff]
    exact ⟨⟨by linarith only [a1,b4],by linarith only [a3,h7,h8,hB]⟩,
      by linarith only [h4,h5,h8,ys,hA],by linarith only [ys,h7,h8,hA]⟩
  -- Intersect the three vertical intervals with the required neighbourhood.
  unfold lo at ul
  unfold hi at uh
  simp only [max_le_iff,le_min_iff] at ul uh
  obtain ⟨⟨ua,uc⟩,ue,up⟩ := ul
  obtain ⟨⟨ub,uf⟩,ud,um⟩ := uh
  have good : max c (max (e-u) (u-h)) ≤ min d (min (f-u) (u-g)) := by
    simp only [max_le_iff,le_min_iff]
    repeat' constructor
    all_goals linarith only [h3,h4,h5,h6,h7,h8,uc,ue,up,uf,ud,um]
  obtain ⟨v,vl,vh,vy,yv⟩ := pin good (add_nonneg hA hB)
    (show max c (max (e-u) (u-h)) ≤ y+(A+B) from max_le
      (by linarith only [a3,hB]) (max_le (by linarith only [R]) (by linarith only [W])))
    (le_min (by linarith only [a4,hB]) (le_min (by linarith only [S]) (by linarith only [T])))
  simp only [max_le_iff,le_min_iff] at vl vh
  exact ⟨u,v,⟨ua,ub,vl.1,vh.1, by linarith only [vl.2.1], by linarith only [vh.2.1],
    by linarith only [vh.2.2], by linarith only [vl.2.2]⟩,
    abs_le.mpr ⟨by linarith only [Ux],by linarith only [Xu]⟩,
    abs_le.mpr ⟨by linarith only [vy],by linarith only [yv]⟩⟩

end
end Board
