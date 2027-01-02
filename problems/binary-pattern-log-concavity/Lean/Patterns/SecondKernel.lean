import Mathlib.Data.Real.Basic

/-!
# Integer arithmetic for the second correction

A register stores mass, total cost and total squared cost. At score k
all three entries share the scale (6d)^k. Here d is the denominator
of the activity N/d. Multiplying by six makes the sums of the first
p integers and of their squares integral without any division.

The same formulas over ℝ allow N to vary between consecutive
integers. Every expression below is monotone on nonnegative inputs.
-/

namespace Patterns.Weighted.Second.Bounds

structure Moments (R : Type*) where
  m : R
  c : R
  e : R

variable {R : Type*} [CommSemiring R]

def initial (p d : R) : Moments R :=
  ⟨6*p*d,3*p*(p+1)*d,p*(p+1)*(2*p+1)*d⟩

def advance (p d N : R) (x y : Moments R) : Moments R :=
  let a := initial p d
  let b := 36*N*d
  ⟨a.m*y.m + b*x.m,
    a.m*y.c + a.c*y.m + b*(x.c+p*x.m),
    a.m*y.e + 2*a.c*y.c + a.e*y.m + b*(x.e+2*p*x.c+p^2*x.m)⟩

/-- The pair at index n describes scores n and n+1. -/
def run (p d N : R) : ℕ → Moments R × Moments R
  | 0 => (⟨1,0,0⟩,initial p d)
  | i+1 =>
    let r := run p d N i
    (r.2,advance p d N r.1 r.2)

/-- Positive and negative contributions to 24 m² times the logarithmic
coefficient. Here k is the original score, so the degree is k+1. -/
def plus (k : ℕ) (x : Moments R) : R :=
  12*((k:R)+1)*k*x.e*x.m

def minus (k : ℕ) (x : Moments R) : R :=
  12*((k:R)+1)*k*x.c^2 + 3*((k:R)+1)*(2*x.c+k*x.m)^2 +
    ((k:R)+1)*k*(k+2)*x.m^2

def positive (n : ℕ) (x y z : Moments R) : R :=
  2*plus (n+1) y*x.m^2*z.m^2 + minus n x*y.m^2*z.m^2 + minus (n+2) z*x.m^2*y.m^2

def negative (n : ℕ) (x y z : Moments R) : R :=
  2*minus (n+1) y*x.m^2*z.m^2 + plus n x*y.m^2*z.m^2 + plus (n+2) z*x.m^2*y.m^2

/-- Input n corresponds to the central score j = n+1. Keep the two
sums separate so the endpoints of an interval can be used in either order. -/
def totals (p d N : R) (n : ℕ) : R × R :=
  let r := run p d N n
  let z := advance p d N r.1 r.2
  (positive n r.1 r.2 z,negative n r.1 r.2 z)

end Patterns.Weighted.Second.Bounds
