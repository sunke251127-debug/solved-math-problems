import SplitHighParameters

/-! Fixed-point lower bounds only in the finite region. Each quotient
is a natural-number division. The unbounded cases use exact comparisons. -/
namespace Screening.Split.High
variable {t c B h w d D L X Y Z R a : ℕ}


def N : ℕ := 1099511627776

def c3 (h : ℕ) := h*(h-1)*(h-2)
def headN (h l : ℕ) := N/(h*(h-l))
def windN (h B : ℕ) := 4*N/c3 (h+B)
def rateN (h d a : ℕ) := 2*(a+1)*N/((d+(a+1))*c3 (h+a))
def tieN (h d R : ℕ) := min (rateN h d 0) (rateN h d R)
def heavyN (h R : ℕ) := min (rateN h 1 1) (rateN h 1 R)

def oneN (B h D L Z : ℕ) :=
  headN h L + headN h 1 + (D-L)*heavyN h (B-D) + Z*windN h B

def twoN (B h d D X Y Z : ℕ) :=
  2*headN h 1 + X*tieN h D (B-d) + Y*tieN h d (B-D) + Z*windN h B

def up : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && up n p

def band (l u : ℕ) (p : ℕ → Bool) := up (u+1-l) (fun i => p (i+l))

/-- Use the minimum slope at L = 1 whenever it suffices. -/
def proxy (B h D Z : ℕ) :=
  2*headN h 1 + (D-1)*min (N/(h*(h-1)*(h-1))) (heavyN h (B-D)) + Z*windN h B

def checkLeaf (t c B h w D : ℕ) : Bool :=
  let Z := h-1-D
  let lo := max 1 (c*t+c+1-(c*D+w))
  decide ((w*D+D+1)*N < ((t+1)*(c*t+2)/2)*proxy B h D Z*D) ||
  band lo D fun L =>
    decide ((w*D+D+1)*N < ((t+1)*(c*t+2)/2)*oneN B h D L Z*D)

def checkDual (t c B h w D : ℕ) : Bool :=
  band 2 D fun d =>
    band 0 (min (d-1) (h-1-D)) fun X =>
      let Y := X+D-d
      let Z := h-1-D-X
      if X+Y+Z=0 then true else
      if (t < d+D ∧ 1 ≤ X) ∨ c*t ≤ c*D+Y then
        decide ((w*d*D+D+d)*N < ((t+1)*(c*t+2)/2)*twoN B h d D X Y Z*d*D)
      else true

def layer (p : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (B : ℕ) :=
  band 2 ((B+2)/3) fun c =>
    band 1 c fun w =>
      let t := B+1-c
      let h := B+2-w
      band 2 (h-1) (p t c B h w)

def smallPairs := band 5 15 (layer checkDual)
def smallLeaves := band 5 31 (layer checkLeaf)

set_option maxHeartbeats 3000000 in
theorem passed_pairs : smallPairs = true := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem passed_leaves : smallLeaves = true := by decide +kernel

end Screening.Split.High
