import Patterns.DimerSignSupport

/-!
# Four coefficient products at an arbitrary boundary multiplier

The common middle binomial degree is s+1. For length r the
second summand in block accounts for a boundary correction.
All three terms arising from that correction vanish at degree r.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {a h t : ℤ}

def part (N : ℤ) (s : ℕ) (a h t : ℤ) :=
  convolve t (coef N (s+1) a) (coef N (s+1) (a+h)) -
    convolve t (coef N s (a-1)) (coef N (s+2) (a+h+1))

def mixed (N : ℤ) (s : ℕ) (a t : ℤ) :=
  convolve t (coef N (s+1) a) (coef N (s+1) (a+1)) -
    convolve t (coef N s a) (coef N (s+2) (a+1))

def block (N : ℤ) (s : ℕ) (a : ℤ) (e : ℝ) (i : ℤ) :=
  coef N s a i + e * coef N s (a-1) i

def detAt (N : ℤ) (s : ℕ) (r : ℤ) (e : ℝ) (t : ℤ) :=
  convolve t (block N (s+1) r e) (block N (s+1) r e) -
    convolve t (block N s (r-1) e) (block N (s+2) (r+1) e)

theorem part_out (hh : h=0 ∨ h=1) (ht : a < t) (N : ℤ) (s : ℕ) :
    part N s a h t = 0 := by
  rw [part,convolve_out N _ _ (by omega : a+(a+h) < 2*t),
    convolve_out N _ _ (by omega : a-1+(a+h+1) < 2*t),sub_zero]

theorem mixed_out (ht : a < t) (N : ℤ) (s : ℕ) : mixed N s a t = 0 := by
  rw [mixed,convolve_out N _ _ (by omega : a+(a+1) < 2*t),
    convolve_out N _ _ (by omega : a+(a+1) < 2*t),sub_zero]

end Patterns.Weighted.DimerSign
