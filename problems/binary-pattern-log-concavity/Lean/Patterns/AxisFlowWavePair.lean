import Patterns.AxisFlowWaveDerivative
import Patterns.AxisFlowWaveBody

/-!
# An affine rate in the score increment

At each root the power carries the exponential
score dependence. Its coefficient in the marked
wave is affine in the score, with no division by
the boundary amplitude.
-/

noncomputable section
namespace Patterns.Weighted.AxisFlow
open Finset

variable {p n s r a b i j m k : ℕ} {x z t w q u v : ℝ} {X Y U V A B D J H M S Z : ℂ}

def waveCoeff (S D A U R E J H : ℂ) (r : ℕ) :=
  (H+r*(J/D))*(A+U)+E*(A-R)+J/D*(A-S/D*(A+U))

theorem wave_coeff (S D A U R E J H : ℂ) (r : ℕ) :
    waveCoeff S D A U R E J H r =
      H*(A+U)+E*(A-R)+J*waveFactor S D A U r := by
  unfold waveCoeff waveFactor
  simp only [div_eq_mul_inv,inv_pow]
  ring

theorem wave_body_pair (hs : S = A+B) (hz : Z = -(A*B)) (h : A ≠ B)
    (U R E J H : ℂ) (r : ℕ) :
    (A-B)*waveBody S Z U R E J H r =
      waveCoeff S (A-B) A U R E J H r*A^r-waveCoeff S (B-A) B U R E J H r*B^r := by
  have ht : (A-B)*(waveF S Z (r+1)-R*waveF S Z r) =
      (A-R)*A^r-(B-R)*B^r := by
    rw [mul_sub,mul_left_comm (A-B) R,wave_split hs hz,wave_split hs hz,
      pow_succ' A r,pow_succ' B r]
    ring
  rw [waveBody,mul_add,mul_add,mul_left_comm (A-B) H,mul_left_comm (A-B) E,
    mul_left_comm (A-B) J,ht,wave_value_split hs hz,wave_mark_pair hs hz h,
    wave_coeff,wave_coeff]
  ring

end Patterns.Weighted.AxisFlow
