import Patterns.ExcessReindex

/-!
# The two normalized counting polynomials

Both are finite sums. The asymptotic argument depends only on these
polynomials and can be checked separately from the proof that they
represent the original counts.
-/

noncomputable section
namespace Patterns.Weighted.Excess
open Finset

def scaled (q : ℝ) (b j : ℕ) := (b.choose j : ℝ) * q^j

def atom (q : ℝ) (r s m j : ℕ) :=
  scaled (2*q) ((r+j)/2) j * scaled q (s+(m-j)/2) ((m-j)/2)

def normal (q x : ℝ) (r s m : ℕ) :=
  ∑ j ∈ singles m, atom q r s m j * x^j

def front (q x : ℝ) (r s m : ℕ) :=
  if m=0 then 0 else normal q x r s (m-1)

def profile (e : Bool) (q x : ℝ) (r s m : ℕ) :=
  if e then front q x r s m + 2*x*normal q x (r-1) s m else normal q x r s m

def scale (e : Bool) (u v : ℝ) (r m : ℕ) :=
  u^r * v^m / (if e then v else 1)

def quotientAt (e : Bool) (r s m : ℕ) (q x : ℝ) :=
  profile e q x (r-1) (s-1) (m+3) * profile e q x (r+1) (s+1) (m-3) /
    profile e q x r s m ^ 2

def rate (e : Bool) (r s m : ℕ) (q x : ℝ) :=
  4*x^2*(1+q) * (quotientAt e r s m q x - 1)

end Patterns.Weighted.Excess
