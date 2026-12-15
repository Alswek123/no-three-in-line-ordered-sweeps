import OddProjective

noncomputable section
open Polynomial Finset Module
namespace OddSecants
variable {K : Type*} [Field K]
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
open scoped Classical

variable {F : Type*} [Field F]

/-- Send the line with coefficients n to the line at infinity. -/
def colMap : PG F → Vec F → Vec F
  | .inl (a,b), (x,y,z) => (x,y,a*x+b*y+z)
  | .inr (some m), (x,y,z) => (z,y,x+m*y)
  | .inr none, (x,y,z) => (x,z,y)

/-- The transpose pulls equations in the new coordinates back to the old ones. -/
def rowMap : PG F → Vec F → Vec F
  | .inl (a,b), (x,y,z) => (x+a*z,y+b*z,z)
  | .inr (some m), (x,y,z) => (z,y+m*z,x)
  | .inr none, (x,y,z) => (x,z,y)

def forward (n : PG F) : Change F where
  f := colMap n
  inj := by
    rintro ⟨x,y,z⟩ ⟨p,q,r⟩ e
    rcases n with ⟨a,b⟩|(_|m) <;> simp only [colMap,Prod.mk.injEq] at e ⊢
    · obtain ⟨rfl,rfl,h⟩ := e
      exact ⟨rfl,rfl,add_left_cancel h⟩
    · exact ⟨e.1,e.2.2,e.2.1⟩
    obtain ⟨rfl,rfl,h⟩ := e
    exact ⟨add_right_cancel h,rfl,rfl⟩
  scale := by
    rintro k ⟨x,y,z⟩
    rcases n with ⟨a,b⟩|(_|m) <;> simp [colMap,Prod.smul_mk] <;> ring

def pull (n : PG F) : Change F where
  f := rowMap n
  inj := by
    rintro ⟨x,y,z⟩ ⟨p,q,r⟩ e
    rcases n with ⟨a,b⟩|(_|m) <;> simp only [rowMap,Prod.mk.injEq] at e ⊢
    · obtain ⟨h,k,rfl⟩ := e
      exact ⟨add_right_cancel h,add_right_cancel k,rfl⟩
    · exact ⟨e.1,e.2.2,e.2.1⟩
    obtain ⟨rfl,h,rfl⟩ := e
    exact ⟨rfl,add_right_cancel h,rfl⟩
  scale := by
    rintro k ⟨x,y,z⟩
    rcases n with ⟨a,b⟩|(_|m) <;> simp [rowMap,Prod.smul_mk] <;> (try constructor) <;> ring

theorem transpose_pair (n : PG F) (v w : Vec F) :
    pairing ((pull n).f v) w = pairing v ((forward n).f w) := by
  rcases n with ⟨a,b⟩|(_|m) <;> simp [pairing,pull,forward,rowMap,colMap] <;> ring

theorem third (n : PG F) (v : Vec F) :
    ((forward n).f v).2.2 = pairing (rep n) v := by
  rcases n with ⟨a,b⟩|(_|m) <;> simp [forward,colMap,pairing,rep]

theorem inc_change (n l p : PG F) :
    Inc ((pull n).act l) p ↔ Inc l ((forward n).act p) := by
  obtain ⟨a,ha,ea⟩ := (pull n).act_scale l
  obtain ⟨b,hb,eb⟩ := (forward n).act_scale p
  have left := pair_scale a 1 ((pull n).f (rep l)) (rep p)
  have right := pair_scale 1 b (rep l) ((forward n).f (rep p))
  simp only [mul_one,one_smul] at left
  simp only [one_mul,one_smul] at right
  unfold Inc
  rw [ea,eb,left,right,transpose_pair,mul_eq_zero,mul_eq_zero,or_iff_right ha,or_iff_right hb]

def infinity (F : Type*) [Field F] : PG F := .inl (0,0)

theorem at_infinity (n p : PG F) :
    Inc n p ↔ Inc (infinity F) ((forward n).act p) := by
  obtain ⟨a,ha,e⟩ := (forward n).act_scale p
  unfold Inc
  rw [e]
  simp only [show rep (infinity F) = ((0,0,1):Vec F) from rfl]
  change _ ↔ 0*_ + 0*_ + 1*(a • (forward n).f (rep p)).2.2 = 0
  simp [third,ha]

theorem finite_chart {n p : PG F} (h : ¬ Inc n p) :
    ∃ v : F × F, (forward n).act p = .inl v := by
  have ne := mt (at_infinity n p).mpr h
  cases he : (forward n).act p with
  | inl v => exact ⟨v,rfl⟩
  | inr m =>
    rw [he] at ne
    cases m <;> simp [Inc,pairing,infinity,rep] at ne

end OddSecants
