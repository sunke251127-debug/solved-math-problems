import Patterns.AxisFlowTiltAverage

/-!
# Concentration after conditioning on the binomial weight

The squared distance includes the half unit from the
lattice. The uniform bound uses the four-fifths cut.
A proportional bound costs less when the geometric
distribution was already concentrated.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p s i j n k a b : ℕ} {q M d t u v w x y z A B L U : ℝ}

structure Concentrated (F : OffsetSum) (n s : ℕ) (q M v : ℝ) : Prop extends Tilt s q M where
  mono : Monotone F
  mass : 0 < F (geometric q)
  limit : v ≤ 12/25
  small : (s:ℝ)*F (geometric q*residual n M) ≤ v*M^2*F (geometric q)

variable {F : OffsetSum}

theorem Concentrated.kept (h : Concentrated F n s q M v) :
    binHeight s q ⌊M⌋₊ * ((1-5/8*v)*F (geometric q)) ≤
      q^n*weightedRow F n s := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos h.pos)
  linarith only [h.toTilt.average_floor h.mono n,mul_le_mul_of_nonneg_left h.small
    h.toTilt.peak_pos.le]

theorem Concentrated.row_pos (h : Concentrated F n s q M v) :
    0 < weightedRow F n s := by
  have hh := lt_of_lt_of_le (mul_pos h.toTilt.peak_pos
    (mul_pos (by linarith only [h.limit] : 0 < 1-5/8*v) h.mass)) h.kept
  exact pos_of_mul_pos_right hh (pow_nonneg h.toTilt.q_pos.le _)

theorem Concentrated.uniform (h : Concentrated F n s q M v) :
    (s:ℝ)*around (weightedRow F n) s (M-s-1/2) ≤ M^2/2*weightedRow F n s := by
  apply sub_nonpos.mp
  have hu := h.small.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h.limit (sq_nonneg _)) h.mass.le)
  have hh := (h.toTilt.average_transfer h.mono n).trans
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num)
      h.toTilt.peak_pos.le) (sub_nonpos.mpr hu))
  exact nonpos_of_mul_nonpos_right hh (pow_pos h.toTilt.q_pos n)

theorem Concentrated.relative (h : Concentrated F n s q M v) (hv : 0 ≤ v) :
    (1-5/8*v)*s*around (weightedRow F n) s (M-s-1/2) ≤
      v*M^2*weightedRow F n s := by
  apply le_of_mul_le_mul_left _ (pow_pos h.toTilt.q_pos n)
  have ht : 0 ≤ 1-5/8*v := by linarith only [h.limit]
  have ha := h.toTilt.peak_pos
  linarith only [mul_le_mul_of_nonneg_left (h.toTilt.average_upper h.mono n)
      (by positivity : 0 ≤ (1-5/8*v)*s),
    mul_le_mul_of_nonneg_left h.small (by positivity : 0 ≤ binHeight s q ⌊M⌋₊*(1-5/8*v)),
    mul_le_mul_of_nonneg_left h.kept (by positivity : 0 ≤ v*M^2)]

end Patterns.Weighted.AxisFlow
