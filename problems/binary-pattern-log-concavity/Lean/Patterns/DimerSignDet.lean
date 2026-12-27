import Patterns.DimerSignModel

/-!
# Decompose the determinant coefficient

The parameter e is the boundary multiplier. Keeping it real here
makes all four products explicit. The final specialized comparison
uses e equal to zero or one.
-/

noncomputable section
namespace Patterns.Weighted.DimerSign
open Finset

variable {r t : ℤ}

theorem bilinear (N a b t : ℤ) (s u : ℕ) (e : ℝ) :
    convolve t (block N s a e) (block N u b e) =
      convolve t (coef N s a) (coef N u b) +
      e * convolve t (coef N s (a-1)) (coef N u b) +
      e * convolve t (coef N s a) (coef N u (b-1)) +
      e^2 * convolve t (coef N s (a-1)) (coef N u (b-1)) := by
  unfold convolve
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  unfold block
  ring

theorem decompose (N : ℤ) (s : ℕ) (r t : ℤ) (e : ℝ) :
    detAt N s r e t = part N s r 0 t +
      e * (part N s (r-1) 1 t + mixed N s (r-1) t) + e^2 * part N s (r-1) 0 t := by
  rw [detAt,bilinear,bilinear,
    convolve_swap t (coef N (s+1) r) (coef N (s+1) (r-1))]
  simp only [part,mixed,add_sub_cancel_right,sub_add_cancel,add_zero]
  ring

theorem det_zero (N : ℤ) (s : ℕ) (r t : ℤ) : detAt N s r 0 t = part N s r 0 t := by
  simp [decompose]

theorem det_high (ht : r-1 < t) (N : ℤ) (s : ℕ) (e : ℝ) :
    detAt N s r e t = part N s r 0 t := by
  rw [decompose,part_out (Or.inr rfl) ht,mixed_out ht,part_out (Or.inl rfl) ht]
  ring

theorem det_out (ht : r < t) (N : ℤ) (s : ℕ) (e : ℝ) :
    detAt N s r e t = 0 := by
  rw [det_high (by omega : r-1 < t),part_out (Or.inl rfl) ht]

end Patterns.Weighted.DimerSign
