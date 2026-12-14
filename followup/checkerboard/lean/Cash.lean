import Field

/-! A single rational price list for the finitely many small exceptions.
Use scale 2 (10^14 n)² for the prices and threshold. -/
namespace Board.Cash

def B : ℤ := 100000000000000
def p : ℤ := 21158830156310
def h : ℤ := 6350478436770
def g : ℤ := 72490691406920
def l : ℤ := 79554446391871
def c : ℤ := 54228936641385
def d : ℤ := 66929893514925
def j : ℤ := 7744596734589
def base : ℤ := 2768666551408953998663748525
def raw : ℤ := 3370233505137465540126520545
def threshold : ℤ := 15928260117596586540237426525

def diagonal (n v : ℤ) : ℤ :=
  let X := (n-|v|)*B
  let a := min (X-c*n) 0
  let b := min (d*n-X) 0
  2*max 0 (base*n*n+(l-p)*n*(X-c*n)-a*(a+j*n)-b*(b+j*n))

def axis (n v : ℤ) : ℤ :=
  let X := (n-|v|)*B
  max (max 0 (raw*n*n+2*(p-l)*n*(X-p*n))) ((min (X-l*n) 0)^2-(g-l)^2*n*n)

def add (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | i+1 => add f i+f i

def total (f : ℤ → ℤ → ℤ) (n : ℕ) (b : ℤ) :=
  add (fun i => f n (2*(i:ℤ)-n+1+b)) n

def bill (n : ℕ) (e : ℤ) :=
  2*(2*total axis n 0+total diagonal n e+total diagonal n (((n:ℤ)-1-e)%2))

def excludes (n : ℕ) (k e : ℤ) : Prop :=
  bill n e < threshold*n*n*k
instance (n : ℕ) (k e : ℤ) : Decidable (excludes n k e) := by unfold excludes; infer_instance

end Board.Cash
