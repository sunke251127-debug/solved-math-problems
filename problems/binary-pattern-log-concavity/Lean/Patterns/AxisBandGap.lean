import Patterns.AxisBandMean
import Patterns.AxisFamilies
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Exact logarithmic derivative of a supported gap

A finite tie has three supported rows. The derivative is
the second difference in the mean number of extra hits times
a strictly positive factor, with the sign reversed.
-/

noncomputable section
namespace Patterns.Weighted.AxisBand
open Axis Joint

variable {P K : ℕ} {c : Center} {z : ℝ}

def Supported (c : Center) (z : ℝ) : Prop :=
  0 < c.row z (c.k-1) ∧ 0 < c.row z c.k ∧ 0 < c.row z (c.k+1)

def bend (c : Center) (z : ℝ) :=
  mean c (c.k-1) z + mean c (c.k+1) z - 2 * mean c c.k z

def multiple (c : Center) (z : ℝ) := ((c.k:ℝ)+1) - c.gap z

theorem supported (hz : 0 ≤ z) (hi : 0 < c.row z c.k)
    (h : c.gap z ≤ reference P K z) : Supported c z := by
  refine ⟨?_,hi,?_⟩
  · by_contra! ht
    have he := le_antisymm ht (c.row_nonneg _ hz)
    simp only [Center.gap,he,zero_mul,zero_div,sub_zero,mul_one] at h
    exact (reference_lt P K c.k z).not_ge h
  by_contra! ht
  have he := le_antisymm ht (c.row_nonneg _ hz)
  simp only [Center.gap,he,mul_zero,zero_div,sub_zero,mul_one] at h
  exact (reference_lt P K c.k z).not_ge h

theorem multiple_eq (c : Center) (z : ℝ) :
    multiple c z = ((c.k:ℝ)+1) * (c.row z (c.k-1)*c.row z (c.k+1) / c.row z c.k ^ 2) := by
  unfold multiple Center.gap
  ring

theorem Supported.positive (h : Supported c z) : 0 < multiple c z := by
  rw [multiple_eq]
  exact mul_pos (by positivity) (div_pos (mul_pos h.1 h.2.2) (sq_pos_of_pos h.2.1))

private theorem quotient {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hz : 0 < z) (A B D k : ℝ) :
    -(k * (a*d/b^2) * (A/a + D/d - 2*(B/b))) / z =
      k * (-(((A/z*d+a*(D/z))*b^2-a*d*(↑(2:ℕ)*b^(2-1:ℕ)*(B/z)))/(b^2)^2)) := by
  norm_num
  field_simp
  <;> ring

theorem gap_deriv (hz : 0 < z) (h : Supported c z) :
    HasDerivAt c.gap (-(multiple c z * bend c z) / z) z := by
  have hl := row_deriv c (c.k-1) hz
  have hm := row_deriv c c.k hz
  have hr := row_deriv c (c.k+1) hz
  have hd := (hl.mul hr).fun_div (hm.fun_pow 2) (sq_pos_of_pos h.2.1).ne'
  rw [multiple_eq,bend,mean,mean,mean,quotient h.1 h.2.1 h.2.2 hz]
  exact (hd.const_sub (1:ℝ)).const_mul ((c.k:ℝ)+1)

end Patterns.Weighted.AxisBand
