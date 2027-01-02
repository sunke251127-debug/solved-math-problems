import Patterns.AxisFlowTiltMoments

/-!
# Two estimates for the conditional second moment

A geometric tilt at the center avoids using
the least possible remaining length. All factors
are retained until the positive scale cancels.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

variable {F : OffsetSum}

theorem Tilt.average_floor (h : Tilt s q M) (hf : Monotone F) (n : ℕ) :
    binHeight s q ⌊M⌋₊ * (M^2*F (geometric q)-5/8*s*F (geometric q*residual n M)) ≤
      M^2*q^n*weightedRow F n s := by
  have hh : binHeight s q ⌊M⌋₊ •
      (M^2 • geometric q-(5/8*(s:ℝ)) • (geometric q*residual n M)) ≤
        (M^2*q^n) • shifted n s := fun a => h.offset_floor n a
  have he := hf hh
  simpa only [map_smul,map_sub,smul_eq_mul,weightedRow] using he

theorem Tilt.average_transfer (h : Tilt s q M) (hf : Monotone F) (n : ℕ) :
    q^n * (s*around (weightedRow F n) s (M-s-1/2)-M^2/2*weightedRow F n s) ≤
      4/5*binHeight s q ⌊M⌋₊ * (s*F (geometric q*residual n M)-12/25*M^2*F (geometric q)) := by
  have hh : q^n • ((s:ℝ) • (residual n M * shifted n s)-(M^2/2) • shifted n s) ≤
      (4/5*binHeight s q ⌊M⌋₊) • ((s:ℝ) • (geometric q*residual n M)-
        (12/25*M^2) • geometric q) := fun a => h.offset_transfer n a
  have he := hf hh
  simpa only [map_smul,map_sub,smul_eq_mul,weightedRow,weighted_residual] using he

theorem Tilt.average_upper (h : Tilt s q M) (hf : Monotone F) (n : ℕ) :
    q^n*around (weightedRow F n) s (M-s-1/2) ≤
      binHeight s q ⌊M⌋₊ * F (geometric q*residual n M) := by
  have hh : q^n • (residual n M * shifted n s) ≤
      binHeight s q ⌊M⌋₊ • (geometric q*residual n M) := by
    intro a
    simp only [Pi.smul_apply,Pi.mul_apply,smul_eq_mul,geometric]
    rw [mul_left_comm,h.product]
    have ht := mul_le_mul_of_nonneg_left (h.peak (n-a))
      (mul_nonneg (pow_nonneg h.q_pos.le a) (show 0 ≤ residual n M a from sq_nonneg _))
    linarith only [ht]
  simpa only [map_smul,smul_eq_mul,weighted_residual] using hf hh

end Patterns.Weighted.AxisFlow
